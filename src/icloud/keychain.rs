use std::{collections::{BTreeMap, HashMap, HashSet}, io::{Cursor, Read}, ops::Deref, sync::Arc, time::Duration};

use aes_gcm::{AesGcm, Nonce};
use cloudkit_derive::CloudKitRecord;
use cloudkit_proto::{Bottle, CloudKitRecord, CreateSubscriptionRequest, CuttlefishChange, CuttlefishChanges, CuttlefishEstablshRequest, CuttlefishFetchChangesRequest, CuttlefishFetchChangesResponse, CuttlefishFetchRecoverableTlkSharesRequest, CuttlefishFetchRecoverableTlkSharesResponse, CuttlefishFetchViableBottleRequest, CuttlefishFetchViableBottleResponse, CuttlefishJoinWithVoucherRequest, CuttlefishJoinWithVoucherResponse, CuttlefishPeer, CuttlefishRecoverableTlkShare, CuttlefishResetRequest, CuttlefishResetResponse, CuttlefishSerializedKey, CuttlefishUpdateTrustRequest, CuttlefishUpdateTrustResponse, EscrowData, EscrowMeta, FunctionInvokeResponse, Identifier, OtBottle, OtInternalBottle, OtPrivateKey, PeerDynamicInfo, PeerPermanentInfo, PeerStableInfo, Record, RecordZoneIdentifier, ResponseOperation, SignedInfo, Subscription, TlkShare, ViewKeys, Voucher, ot_bottle::OtAuthenticatedCiphertext, record::{Field, Reference, reference}, request_operation::header::{ContainerEnvironment, IsolationLevel}, response_operation, view_keys::ViewKey};
use deku::{DekuContainerWrite, DekuRead, DekuUpdate, DekuWrite};
use hkdf::Hkdf;
use icloud_auth::AppleAccount;
use keystore::{AesKeystoreKey, EcCurve, EcKeystoreKey, EncryptMode, KeystoreAccessRules, KeystoreDeriveKey, KeystoreDigest, KeystoreKey, KeystorePadding, KeystorePublicKey, KeystoreSignKey, keystore};
use omnisette::{AnisetteProvider, ArcAnisetteClient};
use openssl::{bn::{BigNum, BigNumContext}, derive::Deriver, ec::{EcGroup, EcKey, EcPoint, PointConversionForm}, encrypt::Encrypter, hash::MessageDigest, nid::Nid, pkcs5::pbkdf2_hmac, pkey::{HasPublic, PKey, Private, Public}, rsa::Padding, sha::{sha1, sha256}, sign::{Signer, Verifier}, stack::Stack, symm::{decrypt, encrypt, Cipher}, x509::{store::{X509Store, X509StoreBuilder}, X509StoreContext, X509}};
use plist::{Data, Date, Dictionary, Value};
use tokio::sync::Mutex;
use uuid::Uuid;

use std::str::FromStr;
use log::{debug, info, warn};
use reqwest::header::{HeaderMap, HeaderName};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use chrono::{DateTime, NaiveDateTime, Utc};

use cloudkit_proto::{CloudKitEncryptor, RecordIdentifier};
use prost::Message;
use deku::DekuContainerRead;
use aes_gcm::aead::Aead;
use aes_gcm::KeyInit;
use aes_siv::{siv::CmacSiv, Aes256SivAead};

use cloudkit_proto::CuttlefishEstablishResponse;
use crate::{TokenProvider, cloudkit::{CreateSubscriptionOperation, DeleteRecordOperation, SaveRecordOperation, ZoneDeleteOperation, ZoneSaveOperation, record_identifier, should_reset}, keychain, pcs::PCSKey, util::{DebugRwLock, DebugMutex, ec_key_from_apple, ec_key_to_apple}};
use aes::{cipher::{consts::{U12, U16, U32}, Unsigned}, Aes128, Aes256};
use sha2::{digest::FixedOutputReset, Digest, Sha256, Sha384};
use srp::{client::{SrpClient, SrpClientVerifier}, groups::G_2048, server::SrpServer};
use crate::{aps::APSInterestToken, auth::MobileMeDelegateResponse, cloudkit::{CloudKitClient, CloudKitContainer, CloudKitOpenContainer, CloudKitSession, FetchRecordChangesOperation, FunctionInvokeOperation, ALL_ASSETS}, util::{CompactECKey, base64_decode, base64_decode_checked, base64_encode, bin_deserialize, bin_deserialize_opt_vec, bin_serialize, bin_serialize_opt_vec, decode_hex, decode_uleb128, duration_since_epoch, ec_deserialize_priv, ec_serialize_priv, encode_hex, kdf_ctr_hmac, plist_to_bin, plist_to_string, proto_deserialize, proto_deserialize_opt, proto_serialize, proto_serialize_opt, rfc6637_unwrap_key, NSData, NSDataClass, REQWEST}, APSConnection, APSMessage, IdentityManager, KeyedArchive, OSConfig, PushError, ZoneKeyMissingReason};

use backon::{BackoffBuilder, ConstantBuilder, ExponentialBuilder};
use backon::Retryable;
use keystore::KeystoreEncryptKey;

// ansi_x963_kdf (use crate later, current dependencies are broken)
#[inline]
pub fn derive_key_into<D>(secret: &[u8], shared_info: &[u8], key: &mut [u8])
where
    D: Digest + FixedOutputReset,
{
    if secret.is_empty() {
        panic!("nosecret");
    }

    if key.is_empty() {
        panic!("nooutput");
    }

    // 1. Check that |Z| + |SharedInfo| + 4 < hashmaxlen
    // where "hashmaxlen denote the maximum length in octets of messages that can be hashed using Hash".
    // N.B.: `D::OutputSize::U64 * (u32::MAX as u64)`` is currently used as an approximation of hashmaxlen.
    if secret.len() as u64 + shared_info.len() as u64 + 4 >= D::OutputSize::U64 * (u32::MAX as u64)
    {
        panic!("inputoverflow");
    }

    // 2. Check that keydatalen < hashlen × (2^32 − 1)
    if key.len() as u64 >= D::OutputSize::U64 * (u32::MAX as u64) {
        panic!("counteroverflow");
    }

    let mut digest = D::new();

    // 3. Initiate a 4 octet, big-endian octet string Counter as 00000001
    let mut counter: u32 = 1;

    // 4. For i = 1 to keydatalen/hashlen,
    for chunk in key.chunks_mut(D::OutputSize::USIZE) {
        // 4.1 Compute Ki = Hash(Z ‖ Counter ‖ [SharedInfo]) using the selected hash function
        Digest::update(&mut digest, secret);
        Digest::update(&mut digest, counter.to_be_bytes());
        Digest::update(&mut digest, shared_info);
        chunk.copy_from_slice(&digest.finalize_reset()[..chunk.len()]);
        // 4.2. Increment Counter
        counter += 1;
    }

}

pub struct PCSMeta {
    pub pcsservice: i64,
    pub pcspublicidentity: Vec<u8>,
    pub pcspublickey: Vec<u8>,
}

#[derive(CloudKitRecord, Debug, Default, Clone)]
#[cloudkit_record(type = "currentitem")]
pub struct CuttlefishCurrentItem {
    item: cloudkit_proto::record::Reference,
}

#[derive(CloudKitRecord, Debug, Default, Clone)]
#[cloudkit_record(type = "item")]
pub struct CuttlefishEncItem {
    gen: i64, // 0
    pcspublickey: Option<Vec<u8>>, // compressed
    data: Vec<u8>,
    pcsservice: Option<i64>,
    pcspublicidentity: Option<Vec<u8>>,
    server_wascurrent: Option<i64>,
    parentkeyref: cloudkit_proto::record::Reference,
    uploadver: String, // iphone 21.6.0 (19H384)
    #[cloudkit(rename = "server_suggestDeletion")]
    server_suggest_deletion: Option<i64>,
    wrappedkey: String,
    encver: i64, // 2
}

impl CuttlefishEncItem {
    fn authenticated_data_v2(&self, uuid: &str, fields: &[Field]) -> BTreeMap<String, Vec<u8>> {
        info!("AAD v2");
        let mut aad = BTreeMap::from_iter([
            ("UUID", uuid.as_bytes().to_vec()),
            ("encver", self.encver.to_le_bytes().to_vec()),
            ("gen", self.r#gen.to_le_bytes().to_vec()),
            ("wrappedkey", self.parent_key_id().as_bytes().to_vec()),
        ].map(|(a, s)| (a.to_string(), s)));

        if let Some(service) = &self.pcsservice {
            aad.insert("pcsservice".to_string(), service.to_le_bytes().to_vec());
        }
        if let Some(pcspublicidentity) = &self.pcspublicidentity {
            aad.insert("pcspublicidentity".to_string(), pcspublicidentity.to_vec());
        }
        if let Some(pcspublickey) = &self.pcspublickey {
            aad.insert("pcspublickey".to_string(), pcspublickey.to_vec());
        }

        // -[CKKSItem makeAuthenticatedDataDictionaryUpdatingCKKSItemEncVer2:] adds every field it
        // doesn't know (bar server_*), serialized the same way a TLK share signs its extras.
        for field in fields {
            let Some(name) = field.identifier.as_ref().and_then(|i| i.name.as_deref()) else { continue };
            if Self::AAD_KNOWN_KEYS.contains(&name) || name.starts_with("server_") { continue }
            if let Some(bytes) = field.value.as_ref().and_then(ckks_extra_field_bytes) {
                aad.insert(name.to_string(), bytes);
            }
        }

        aad
    }

    /// The record keys the v2 AAD builds itself or leaves out; every other key is authenticated as an extra.
    const AAD_KNOWN_KEYS: &'static [&'static str] = &["gen", "pcspublickey", "UUID", "data", "pcsservice", "pcspublicidentity", "parentkeyref", "uploadver", "wrappedkey", "encver"];

    fn authenticated_data_v1(&self, uuid: &str) -> BTreeMap<String, Vec<u8>> {
        info!("AAD v1");
        BTreeMap::from_iter([
            ("UUID", uuid.as_bytes().to_vec()),
            ("encver", self.encver.to_le_bytes().to_vec()),
            ("gen", self.r#gen.to_le_bytes().to_vec()),
            ("wrappedkey", self.parent_key_id().as_bytes().to_vec()),
        ].map(|(a, s)| (a.to_string(), s)))
    }

    fn parent_key_id(&self) -> &str {
        self.parentkeyref.record_identifier.as_ref().unwrap().value.as_ref().unwrap().name()
    }

    fn encrypt(&mut self, uuid: &str, key: &SivKey, data: Dictionary) -> Result<(), PushError> {
        let record_key: [u8; 64] = rand::random();
        self.wrappedkey = base64_encode(&key.encrypt(&record_key));

        let mut cipher = CmacSiv::<Aes256>::new_from_slice(&record_key).unwrap();

        let iv: [u8; 16] = rand::random();
        let aad = self.authenticated_data_v2(uuid, &[]);

        let mut headers = vec![iv.to_vec()];
        headers.extend(aad.into_values());
        
        let mut data = plist_to_bin(&data)?;
        data.push(0x80);

        const BLOCK_PAD_SIZE: usize = 20;
        let mut blocks = (data.len() + (BLOCK_PAD_SIZE - 1)) / BLOCK_PAD_SIZE;
        if blocks == 1 {
            blocks += 1;
        }

        data.resize(blocks * BLOCK_PAD_SIZE, 0);

        let data = cipher.encrypt::<&[Vec<u8>], &Vec<u8>>(&headers, &data).unwrap();
        self.data = [&iv[..], &data].concat();
        

        Ok(())
    }

    fn decrypt(&self, uuid: &str, record: &Record, keystore: &KeychainKeyStore, keystore_key: &SivKey) -> Result<Dictionary, PushError> {
        let item = keystore.get_key_id(self.parent_key_id()).ok_or(PushError::DecryptionKeyNotFound(self.parent_key_id().to_string()))?;
        let result = item.decrypt(&keystore_key, &base64_decode(&self.wrappedkey));

        let mut cipher = CmacSiv::<Aes256>::new_from_slice(&result).unwrap();

        let aad = if self.encver == 1 { self.authenticated_data_v1(uuid) } else { self.authenticated_data_v2(uuid, &record.record_field) };

        let mut headers = vec![self.data[..16].to_vec()];
        headers.extend(aad.into_values());

        let mut data = cipher.decrypt::<&[Vec<u8>], &Vec<u8>>(&headers, &self.data[16..]).unwrap();

        let mut ptr = data.len();
        while ptr > 0 {
            ptr -= 1;
            if data[ptr] == 0 {
                continue
            } else if data[ptr] == 0x80 {
                data.resize(ptr, 0);
                break;
            } else {
                panic!("Bad padding!");
            }
        }

        info!("data {}", encode_hex(&data));

        Ok(plist::from_bytes(&data)?)
    }
}



#[derive(CloudKitRecord, Debug, Default)]
#[cloudkit_record(type = "synckey")]
pub struct CuttlefishSyncKey {
    uploadver: String,
    wrappedkey: String,
    class: String,
    parentkeyref: Option<cloudkit_proto::record::Reference>,
}

#[derive(CloudKitRecord, Debug, Default)]
#[cloudkit_record(type = "tlkshare")]
pub struct CuttlefishTlkShare {
    receiver: String,
    curve: i64,
    #[cloudkit(rename = "receiverPublicEncryptionKey")]
    receiver_public_encryption_key: String,
    sender: String,
    parentkeyref: Option<cloudkit_proto::record::Reference>,
    wrappedkey: String,
    poisoned: i64,
    epoch: i64,
    version: i64,
    signature: String,
}

impl CuttlefishTlkShare {
    /// The record keys -[CKKSTLKShare dataForSigning:] knows about; every other key is signed as an extra.
    const KNOWN_KEYS: &'static [&'static str] = &["sender", "receiver", "receiverPublicEncryptionKey", "curve", "epoch", "poisoned", "signature", "version", "parentkeyref", "wrappedkey"];

    // `fields` is the record this share was decoded from. Apple signs every field it doesn't know
    // (bar server_*) after the positional ones, sorted by key, so a newer device can add fields
    // without breaking older verifiers. Leaving them out fails every share that carries one.
    fn data_for_signing(&self, fields: &[Field]) -> Vec<u8> {
        let mut data = [
            &self.version.to_le_bytes()[..],
            self.receiver.as_bytes(),
            self.sender.as_bytes(),
            &base64_decode(&self.wrappedkey),
            &self.curve.to_le_bytes()[..],
            &self.epoch.to_le_bytes()[..],
            &self.poisoned.to_le_bytes()[..],
        ].concat();

        let mut extras = BTreeMap::new();
        for field in fields {
            let Some(name) = field.identifier.as_ref().and_then(|i| i.name.as_deref()) else { continue };
            if Self::KNOWN_KEYS.contains(&name) || name.starts_with("server_") { continue }
            if let Some(bytes) = field.value.as_ref().and_then(ckks_extra_field_bytes) {
                extras.insert(name, bytes);
            }
        }
        for bytes in extras.into_values() {
            data.extend(bytes);
        }
        data
    }

    fn open(&self, encryption_key: &impl KeystoreDeriveKey) -> Result<CuttlefishSerializedKey, PushError> {
        let decoded = KeyedArchive::expand(&base64_decode(&self.wrappedkey))?;
        let wrapped: IESCiphertext = plist::from_value(&plist::to_value(&decoded)?)?;
        Ok(CuttlefishSerializedKey::decode(Cursor::new(&wrapped.decrypt(encryption_key)?))?)
    }
}

/// How CKKS serializes a record field it doesn't know, both in -[CKKSTLKShare dataForSigning:] and in
/// an item's v2 authenticated data; None for the kinds it skips (references, lists, assets, locations).
fn ckks_extra_field_bytes(value: &cloudkit_proto::record::field::Value) -> Option<Vec<u8>> {
    if let Some(s) = &value.string_value {
        return Some(s.as_bytes().to_vec());
    }
    if let Some(b) = &value.bytes_value {
        return Some(b.clone());
    }
    if let Some(date) = &value.date_value {
        // CloudKit counts from 2001, not 1970. NSISO8601DateFormatter prints whole seconds in UTC, but
        // CFDateFormatter first rounds to the nearest millisecond ((t + 978307200) * 1000 + 0.5), so the
        // last half-millisecond of a second prints as the next second.
        let millis = ((date.time? + 978307200.0) * 1000.0 + 0.5).floor() as i64;
        return Some(DateTime::from_timestamp_millis(millis)?.to_rfc3339_opts(chrono::SecondsFormat::Secs, true).into_bytes());
    }
    // NSNumber goes in as unsignedLongLongValue: two's complement for an integer.
    if let Some(i) = value.signed_value {
        return Some(i.to_le_bytes().to_vec());
    }
    if let Some(d) = value.double_value {
        return Some(nsnumber_double_unsigned_long_long(d).to_le_bytes().to_vec());
    }
    None
}

/// `[[NSNumber numberWithDouble:d] unsignedLongLongValue]`, matched against Foundation on arm64.
/// Foundation keeps a whole double below 2^55 as a tagged integer, which reads back as two's
/// complement. Any other double goes through CFNumber's 128-bit conversion and keeps the low
/// 64 bits; that last cast saturates exactly like `as u64`. Intel Macs return 0x8000000000000000
/// instead for NaN and for negative fractions above about -1024.
fn nsnumber_double_unsigned_long_long(d: f64) -> u64 {
    const TWO_55: f64 = 36028797018963968.0;
    const TWO_64: f64 = 18446744073709551616.0;
    const TWO_127: f64 = 170141183460469231731687303715884105728.0;
    if d.fract() == 0.0 && d.abs() < TWO_55 {
        return d as i64 as u64;
    }
    if d.is_nan() || d < -TWO_127 {
        return 0;
    }
    if d >= TWO_127 {
        return u64::MAX;
    }
    let high = (d / TWO_64).floor();
    (d - high * TWO_64) as u64
}

#[derive(Serialize, Deserialize, Debug)]
pub struct IESCiphertext {
    #[serde(rename = "SFIESAuthenticationCode")]
    authentication_code: Data,
    #[serde(rename = "SFCiphertext")]
    ciphertext: Data,
    #[serde(rename = "SFEphemeralSenderPublicKeyExternaRepresentation")]
    ephermeral_sender: NSData,
}

impl IESCiphertext {
    pub fn new<T: HasPublic>(for_key: &EcKey<T>, plaintext: &[u8]) -> Result<Self, PushError> {
        let group = for_key.group();
        let mut context = BigNumContext::new()?;

        let ephermeral_key = EcKey::generate(group)?;
        let ephermeral_sender = ephermeral_key.public_key().to_bytes(group, PointConversionForm::UNCOMPRESSED, &mut context)?;
        
        let key = PKey::from_ec_key(ephermeral_key)?;
        let pub_key = PKey::from_ec_key(for_key.clone())?;

        let mut deriver = Deriver::new(&key)?;
        deriver.set_peer(&pub_key)?;
        let secret = deriver.derive_to_vec()?;

        let mut data = [0u8; 32 + 16];
        derive_key_into::<Sha256>(&secret, &*ephermeral_sender, &mut data);

        let key: [u8; 32] = data[0..32].try_into().unwrap();
        let iv = &data[32..48];
        let cipher = AesGcm::<Aes256, U16>::new(&key.into());
        let orig_ciphertext = cipher.encrypt(Nonce::from_slice(iv), plaintext).map_err(|_| PushError::AESGCMError)?;

        let mut ciphertext = orig_ciphertext[..orig_ciphertext.len() - 16].to_vec();
        ciphertext.resize(ciphertext.len() + 97 + 16, 0u8); // fill with zeros, not uninitialized memory...

        Ok(Self {
            ephermeral_sender: NSData { data: ephermeral_sender.into(), class: NSDataClass::NSMutableData },
            authentication_code: orig_ciphertext[orig_ciphertext.len() - 16..].to_vec().into(),
            ciphertext: ciphertext.into(),
        })
    }

    pub fn decrypt(&self, key: &impl KeystoreDeriveKey) -> Result<Vec<u8>, PushError> {
        let secret = key.derive(&self.ephermeral_sender)?;
        
        let mut data = [0u8; 32 + 16];
        derive_key_into::<Sha256>(&secret, &*self.ephermeral_sender, &mut data);

        let key: [u8; 32] = data[0..32].try_into().unwrap();
        let iv = &data[32..48];
        let cipher = AesGcm::<Aes256, U16>::new(&key.into());

        let ciphertext_ref = self.ciphertext.as_ref();
        // is this a security bug in SecurityFoundation? It appears this extra data is leaked, uninitialized memory
        let joinedcipher = [&ciphertext_ref[..ciphertext_ref.len() - 97 /* pkey size */ - 16 /* authentication code size */], self.authentication_code.as_ref()].concat();
        
        let decrypted = cipher.decrypt(Nonce::from_slice(iv), &*joinedcipher).map_err(|_| PushError::AESGCMError)?;
        
        Ok(decrypted)
    }
}

#[derive(Clone)]
pub struct SivKey(pub Vec<u8>);

impl SivKey {
    pub fn decrypt(&self, payload: &[u8]) -> Vec<u8> {
        self.try_decrypt(payload).unwrap()
    }

    /// None when this isn't the key the payload was encrypted with.
    fn try_decrypt(&self, payload: &[u8]) -> Option<Vec<u8>> {
        let mut cipher = CmacSiv::<Aes256>::new_from_slice(&self.0).ok()?;

        cipher.decrypt::<&[&[u8]; 0], &&[u8]>(&[], payload).ok()
    }

    pub fn encrypt(&self, payload: &[u8]) -> Vec<u8> {
        let mut cipher = CmacSiv::<Aes256>::new_from_slice(&self.0).unwrap();

        cipher.encrypt::<&[&[u8]; 0], &&[u8]>(&[], payload).unwrap()
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct EncryptedCloudKey (#[serde(serialize_with = "bin_serialize", deserialize_with = "bin_deserialize")] Vec<u8>);
impl EncryptedCloudKey {
    fn new(cloud: &SivKey, access: &SivKey) -> Self {
        Self(access.encrypt(&cloud.0))
    }
    fn decode(&self, access: &SivKey) -> SivKey {
        SivKey(access.decrypt(&self.0))
    }

    pub fn decrypt(&self, access: &SivKey, payload: &[u8]) -> Vec<u8> {
        self.decode(access).decrypt(payload)
    }

    pub fn encrypt(&self, access: &SivKey, payload: &[u8]) -> Vec<u8> {
        self.decode(access).encrypt(payload)
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct CloudKey {
    uuid: String,
    zone_name: String,
    keyclass: String,
    key: EncryptedCloudKey,
}

impl Deref for CloudKey {
    type Target = EncryptedCloudKey;
    
    fn deref(&self) -> &Self::Target {
        &self.key
    }
}

impl CloudKey {
    pub fn serialize(&self, access: &SivKey) -> CuttlefishSerializedKey {
        CuttlefishSerializedKey {
            uuid: Some(self.uuid.clone()),
            zone_name: Some(self.zone_name.clone()),
            keyclass: Some(self.keyclass.clone()),
            key: Some(self.key.decode(access).0),
        }
    }

    pub fn from_serialized_key(key: CuttlefishSerializedKey, access: &SivKey) -> Self {
        Self {
            uuid: key.uuid.unwrap_or_default(),
            zone_name: key.zone_name.unwrap_or_default(),
            keyclass: key.keyclass.unwrap_or_default(),
            key: EncryptedCloudKey::new(&SivKey(key.key.unwrap_or_default()), access),
        }
    }    
}

fn msg_from_bin(bin: &[u8], header_len: usize, section_count: usize) -> (Vec<u8>, Vec<Vec<u8>>) {
    let header = bin[4..header_len + 4].to_vec();
    // add one to section count here because there is one more offset that is EOF
    let total_header_size = header_len + 4 + (section_count + 1) * 4;
    let offsets = bin[header_len + 4..header_len + 4 + section_count * 4].chunks(4).map(|a| {
        let offset = u32::from_be_bytes(a.try_into().unwrap()) as usize;
        let start = total_header_size + offset;
        let size = u32::from_be_bytes(bin[start..start + 4].try_into().unwrap()) as usize;
        bin[start + 4..start + 4 + size].to_vec()
    });
    (header, offsets.collect())
}

struct KeyVaultMessage {
    header: Vec<u8>,
    sections: Vec<Vec<u8>>,
}

impl KeyVaultMessage {
    fn new(header: Vec<u8>) -> Self {
        Self {
            header,
            sections: vec![],
        }
    }


    fn section(&mut self, data: &[u8]) {
        self.sections.push([
            &(data.len() as u32).to_be_bytes(),
            data,
        ].concat());
    }

    fn section_sized(&mut self, data: &[u8], size: usize) {
        let mut total = [
            &(data.len() as u32).to_be_bytes(),
            data,
        ].concat();
        if total.len() > size {
            panic!("Requested section size {size} is smaller than actual size {}", total.len())
        }
        total.resize(size, 0);
        self.sections.push(total);
    }

    fn into_payload(self) -> Vec<u8> {
        let mut body = vec![];
        let mut section_idx = vec![];
        for section in self.sections {
            section_idx.push(body.len());
            body.extend(section);
        }
        section_idx.push(body.len());

        let mut result = [
            (0u32).to_be_bytes().to_vec(),
            self.header,
            section_idx.into_iter().flat_map(|s| (s as u32).to_be_bytes()).collect(),
            body,
        ].concat();

        let len = result.len();
        result[..4].copy_from_slice(&(len as u32).to_be_bytes());

        result
    }
}

#[derive(DekuWrite, DekuRead)]
#[deku(endian = "big")]
struct InnerMessageHeader {
    unk1: u32,
    unk2: u32,
    rounds: u32,
    unk3: u32,
}

fn build_escrow_trust_store() -> X509Store {
    let mut builder = X509StoreBuilder::new().unwrap();

    builder.add_cert(X509::from_der(include_bytes!("escrow_certs/101.crt")).unwrap()).unwrap();
    builder.add_cert(X509::from_der(include_bytes!("escrow_certs/102.crt")).unwrap()).unwrap();
    builder.add_cert(X509::from_der(include_bytes!("escrow_certs/103.crt")).unwrap()).unwrap();
    builder.add_cert(X509::from_der(include_bytes!("escrow_certs/500.crt")).unwrap()).unwrap();

    builder.build()
}

fn create_escrow_blob(dsid: &str, pass: &[u8], record: &[u8], label: &str, cert: &[u8], timestamp: &str) -> Result<Vec<u8>, PushError> {
    let salt: [u8; 64] = rand::random();

    let mut derived_key = [0u8; 16];
    pbkdf2_hmac(pass, &salt, 10000, MessageDigest::sha256(), &mut derived_key)?;

    let encrypted = encrypt(Cipher::aes_128_cbc(), &derived_key, Some(&salt[..16]), record)?;

    let client = SrpClient::<Sha256>::new(&G_2048);

    let verifier = client.compute_verifier(dsid.as_bytes(), &pass, &salt);

    let mut payload = KeyVaultMessage::new(InnerMessageHeader {
        unk1: 160,
        unk2: 0,
        rounds: 10000,
        unk3: 10,
    }.to_bytes()?);
    payload.section_sized(dsid.as_bytes(), 16);
    payload.section(&salt);
    payload.section(&verifier);
    payload.section(&encrypted);
    payload.section_sized(label.as_bytes(), 80);
    payload.section_sized(timestamp.as_bytes(), 24);

    let total_inner = payload.into_payload();

    let raw_hash = sha256(&total_inner);

    let outer_key: [u8; 32] = rand::random();
    let iv: [u8; 16] = rand::random();
    let encrypted = encrypt(Cipher::aes_256_cbc(), &outer_key, Some(&iv), &total_inner)?;
    let joined_body = [&iv[..], &encrypted].concat();

    let hmac_key: [u8; 32] = rand::random();
    let hmac = PKey::hmac(&hmac_key)?;
    let signature = Signer::new(MessageDigest::sha256(), &hmac)?.sign_oneshot_to_vec(&joined_body)?;

    let cert = X509::from_der(cert)?;
    let chain = Stack::new()?;
    let result = X509StoreContext::new()?.init(&build_escrow_trust_store(), &cert, &chain, |c| c.verify_cert())?;
    if !result {
        panic!("Escrow certificates not trusted!");
    }

    let public_key = cert.public_key()?;

    let mut encrypter = Encrypter::new(&public_key.as_ref())?;
    encrypter.set_rsa_padding(Padding::PKCS1_OAEP)?;
    encrypter.set_rsa_oaep_md(MessageDigest::sha1())?;
    encrypter.set_rsa_mgf1_md(MessageDigest::sha1())?;

    let rsa_body = [outer_key, hmac_key].concat();

    let len = encrypter.encrypt_len(&rsa_body)?;
    let mut rsa_cipher = vec![0; len];
    let encrypted_len = encrypter.encrypt(&rsa_body, &mut rsa_cipher)?;
    rsa_cipher.truncate(encrypted_len);

    let der_bytes = public_key.rsa()?.public_key_to_der_pkcs1()?;
    let cert_hash = sha256(&der_bytes);

    #[derive(DekuWrite)]
    #[deku(endian = "big")]
    struct OuterMessageHeader {
        unk1: u32,
        unk2: u32,
        unk3: u32,
        unk4: u32,
        unk5: u32,
    }

    let mut payload = KeyVaultMessage::new(OuterMessageHeader {
        unk1: 161,
        unk2: 1,
        unk3: 0,
        unk4: 0,
        unk5: 10,   
    }.to_bytes()?);
    payload.section(&signature);
    payload.section(&joined_body);
    payload.section(&rsa_cipher);
    payload.section(&cert_hash);
    payload.section(&raw_hash);

    Ok(payload.into_payload())
}

#[derive(Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
enum EscrowCommand {
    Enroll,
    Getclub,
    SrpInit,
    Recover,
    Delete,
    Getrecords
}

impl Default for EscrowCommand {
    fn default() -> Self {
        Self::Enroll
    }
}

impl EscrowCommand {
    fn get_url(&self) -> &'static str {
        match self {
            Self::Enroll => "enroll",
            Self::Getclub => "get_club_cert",
            Self::SrpInit => "srp_init",
            Self::Recover => "recover",
            Self::Delete => "delete",
            Self::Getrecords => "get_records",
        }
    }
}

#[derive(Serialize, Default)]
#[serde(rename_all = "camelCase")]
struct EscrowRequest {
    blob: Option<String>,
    blob_digest: Option<String>,
    command: EscrowCommand,
    dsid: Option<String>,
    label: String,
    metadata: Option<String>,
    #[serde(rename = "transactionUUID")]
    transaction_uuid: String,
    user_action_label: String,
    version: u32,
    base_root_cert_versions: Option<Vec<u32>>,
    trusted_root_cert_versions: Option<Vec<u32>>,
    silent_attempt: Option<bool>,
}

const CUTTLEFISH_CONTAINER: CloudKitContainer = CloudKitContainer {
    database_type: cloudkit_proto::request_operation::header::Database::PrivateDb,
    bundleid: "com.apple.security.cuttlefish",
    containerid: "com.apple.security.keychain",
    env: cloudkit_proto::request_operation::header::ContainerEnvironment::Production,
};

pub const SECURITYD_CONTAINER: CloudKitContainer = CloudKitContainer {
    database_type: cloudkit_proto::request_operation::header::Database::PrivateDb,
    bundleid: "com.apple.securityd",
    containerid: "com.apple.security.keychain",
    env: cloudkit_proto::request_operation::header::ContainerEnvironment::Production,
};

pub struct KeychainClient<P: AnisetteProvider> {
    pub anisette: ArcAnisetteClient<P>,
    pub token_provider: Arc<TokenProvider<P>>,
    pub state: DebugRwLock<KeychainClientState>,
    pub config: Arc<dyn OSConfig>,
    pub update_state: Box<dyn Fn(&KeychainClientState) + Send + Sync>,
    pub container: Mutex<Option<Arc<CloudKitOpenContainer<'static, P>>>>,
    pub security_container: Mutex<Option<Arc<CloudKitOpenContainer<'static, P>>>>,
    pub client: Arc<CloudKitClient<P>>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct EncodedPeer(#[serde(serialize_with = "proto_serialize", deserialize_with = "proto_deserialize")] pub CuttlefishPeer);

impl EncodedPeer {
    pub fn get_peer_info(&self) -> Result<PeerPermanentInfo, PushError> {
        

        let signed_info = self.0.permanent_info.as_ref().expect("Permanent info not found");
        // make sure they are who they say they are
        let computed_hash = format!("SHA256:{}", base64_encode(&sha256(&[signed_info.info(), signed_info.signature()].concat())));
        let represented_hash = self.0.hash.as_ref().unwrap();
        if &computed_hash != represented_hash {
            return Err(PushError::MisrepresentedPeer(computed_hash, represented_hash.clone()))
        }

        let encoded_info = PeerPermanentInfo::decode(Cursor::new(signed_info.info()))?;
        // make sure no one tampered with anything
        let key = PKey::from_ec_key(EcKey::public_key_from_der(encoded_info.signing_key())?)?;
        
        let mut verifier = Verifier::new(MessageDigest::sha384(), &key)?;
        verifier.update("TPPB.PeerPermanentInfo".as_bytes())?;
        verifier.update(signed_info.info())?;
        if !verifier.verify(signed_info.signature())? {
            warn!("Root signature verification failed");
            return Err(PushError::BadMsg)
        }

        // all checks have passed, this peer is genuine
        Ok(encoded_info)
    }

    fn get_encryption_key(&self) -> Result<EcKey<Public>, PushError> {
        Ok(EcKey::public_key_from_der(self.get_peer_info()?.encryption_key())?)
    }

    fn get_signing_key(&self) -> Result<EcKey<Public>, PushError> {
        Ok(EcKey::public_key_from_der(self.get_peer_info()?.signing_key())?)
    }

    fn verify_signature_dig(&self, dig: MessageDigest, data: &[u8], sig: &[u8]) -> Result<(), PushError> {
        let key = PKey::from_ec_key(self.get_signing_key()?)?;
        
        let mut verifier = Verifier::new(dig, &key)?;
        verifier.update(data)?;
        if !verifier.verify(sig)? {
            warn!("Signature verification failed");
            return Err(PushError::BadMsg)
        }
        Ok(())
    }

    fn verify_signature(&self, data: &[u8], sig: &[u8]) -> Result<(), PushError> {
        self.verify_signature_dig(MessageDigest::sha384(), data, sig)
    }

    fn check_payload<T: prost::Message + Default>(&self, msg: &SignedInfo, r#type: &str) -> Result<T, PushError> {
        self.verify_signature(&[r#type.as_bytes(), msg.info()].concat(), msg.signature())?;

        Ok(T::decode(Cursor::new(msg.info()))?)
    }

    fn get_stable_info(&self) -> Result<PeerStableInfo, PushError> {
        self.check_payload(self.0.stable_info.as_ref().expect("Stable info not found"), "TPPB.PeerStableInfo")
    }

    fn get_dynamic_info(&self) -> Result<PeerDynamicInfo, PushError> {
        self.check_payload(self.0.dynamic_info.as_ref().expect("Dynamic info not found!"), "TPPB.PeerDynamicInfo")
    }

    fn get_voucher_unchecked(&self) -> Result<Option<(Voucher, SignedInfo)>, PushError> {
        let Some(info) = self.0.voucher.as_ref() else { return Ok(None) };
        Ok(Some((Voucher::decode(Cursor::new(info.info()))?, info.clone())))
    }

    fn validate_voucher(&self, voucher: &SignedInfo) -> Result<Voucher, PushError> {
        self.check_payload(voucher, "TPPB.Voucher")
    }
}

fn digest_to_md(digest: KeystoreDigest) -> MessageDigest {
    match digest {
        KeystoreDigest::Sha256 => MessageDigest::sha256(),
        KeystoreDigest::Sha1 => MessageDigest::sha1(),
        KeystoreDigest::Sha384 => MessageDigest::sha384(),
    }
}
pub struct SoftEcKey(pub EcKey<Private>);
impl KeystoreKey for SoftEcKey {
    fn alias(&self) -> &str {
        panic!("No alias for software EC Key!")
    }
}
impl KeystorePublicKey for SoftEcKey {
    fn get_public_key(&self) -> Result<Vec<u8>, keystore::KeystoreError> {
        Ok(self.0.public_key_to_der()?)
    }
}
impl KeystoreSignKey for SoftEcKey {
    fn sign(&self, digest: KeystoreDigest, _: KeystorePadding, data: &[u8]) -> Result<Vec<u8>, keystore::KeystoreError> {
        let pkey = PKey::from_ec_key(self.0.clone())?;
        let mut my_signer = Signer::new(digest_to_md(digest), &pkey)?;
        let data = my_signer.sign_oneshot_to_vec(data)?;
        Ok(data)
    }
    fn verify(&self, digest: KeystoreDigest, _: KeystorePadding, data: &[u8], sig: &[u8]) -> Result<bool, keystore::KeystoreError> {
        let pkey = PKey::from_ec_key(self.0.clone())?;
        let mut my_verifier = Verifier::new(digest_to_md(digest), &pkey)?;
        let data = my_verifier.verify_oneshot(sig, data)?;
        Ok(data)
    }
}
impl KeystoreDeriveKey for SoftEcKey {
    fn derive(&self, peer: &[u8]) -> Result<Vec<u8>, keystore::KeystoreError> {
        let group = self.0.group();
        let mut num_context_ref = BigNumContext::new()?;
        let point = EcPoint::from_bytes(group, peer, &mut num_context_ref)?;
        let pub_key = EcKey::from_public_key(group, &point)?;

        let pkey = PKey::from_ec_key(self.0.clone())?;
        let pkey_pub = PKey::from_ec_key(pub_key)?;
        let mut deriver = Deriver::new(&pkey)?;
        deriver.set_peer(&pkey_pub)?;

        Ok(deriver.derive_to_vec()?)
    }
}

pub fn encrypt_entry(key: &mut Dictionary, access: &SivKey) {
    if let Some(Value::Data(d)) = key.remove("v_Data") {
        key.insert("v_Data_Encrypted".to_string(), Value::Data(access.encrypt(&d)));
    }
}

pub fn decrypt_entry(key: &Dictionary, access: &SivKey) -> Dictionary {
    let mut key = key.clone();
    if let Some(Value::Data(d)) = key.remove("v_Data_Encrypted") {
        key.insert("v_Data".to_string(), Value::Data(access.decrypt(&d)));
    }
    key
}

pub struct PrivateUserIdentity {
    encryption: EcKey<Private>,
    signing: EcKey<Private>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct KeychainUserIdentity<Keys> {
    pub identifier: String,
    #[serde(serialize_with = "proto_serialize", deserialize_with = "proto_deserialize")]
    pub info: SignedInfo,
    signing_key: Keys,
    encryption_key: Keys,
    #[serde(serialize_with = "proto_serialize", deserialize_with = "proto_deserialize")]
    current_state: PeerDynamicInfo,
}

impl KeychainUserIdentity<EcKeystoreKey> {
    fn new(mid: &str, model: &str) -> Result<(Self, PrivateUserIdentity), PushError> {
        let curve = EcGroup::from_curve_name(Nid::SECP384R1)?;
        let signing_key_soft = EcKey::generate(&curve)?;
        let encryption_key_soft = EcKey::generate(&curve)?;

        let keystore_signing_details = KeystoreAccessRules {
            digests: vec![KeystoreDigest::Sha384, KeystoreDigest::Sha256],
            ..Default::default()
        };
        keystore().destroy_key(&format!("keychain:signing:{mid}"))?;
        keystore().destroy_key(&format!("keychain:encryption:{mid}"))?;
        let signing_key = EcKeystoreKey::import(&format!("keychain:signing:{mid}"), EcCurve::P384, &signing_key_soft.private_key_to_der()?, KeystoreAccessRules {
            can_sign: true,
            ..keystore_signing_details.clone()
        })?;
        let encryption_key = EcKeystoreKey::import(&format!("keychain:encryption:{mid}"), EcCurve::P384, &encryption_key_soft.private_key_to_der()?, KeystoreAccessRules {
            can_agree: true,
            ..keystore_signing_details
        })?;

        let info = PeerPermanentInfo {
            epoch: Some(1),
            signing_key: Some(signing_key.get_public_key()?),
            encryption_key: Some(encryption_key.get_public_key()?),
            machine_id: Some(mid.to_string()),
            model_id: Some(model.to_string()),
            creation_time: Some(duration_since_epoch().as_millis() as u64),
        };

        let mut item = Self {
            identifier: Default::default(),
            info: Default::default(),
            signing_key,
            encryption_key,
            current_state: PeerDynamicInfo {
                clock: Some(0),
                ..Default::default()
            }
        };
        
        item.info = item.sign_payload(info, "TPPB.PeerPermanentInfo")?;
        item.identifier = format!("SHA256:{}", base64_encode(&sha256(&[item.info.info(), item.info.signature()].concat())));

        Ok((item, PrivateUserIdentity {
            encryption: encryption_key_soft,
            signing: signing_key_soft,
        }))
    }
}

impl<Keys: KeystoreSignKey> KeychainUserIdentity<Keys> {

    fn sign_bytes_dig(&self, dig: KeystoreDigest, bytes: &[u8]) -> Result<Vec<u8>, PushError> {
        let key = self.signing_key.sign(dig, KeystorePadding::None, bytes)?;
        Ok(key)
    }

    fn sign_bytes(&self, bytes: &[u8]) -> Result<Vec<u8>, PushError> {
        self.sign_bytes_dig(KeystoreDigest::Sha384, bytes)
    }

    pub fn sign_payload<T: prost::Message>(&self, message: T, r#type: &str) -> Result<SignedInfo, PushError> {
        let serialized = message.encode_to_vec();
        
        let signature = self.sign_bytes(&[r#type.as_bytes(), &serialized[..]].concat())?;
        Ok(SignedInfo {
            info: Some(serialized),
            signature: Some(signature),
        })
    }

    fn is_in_clique(&self) -> bool {
        self.current_state.includeds.contains(&self.identifier)
    }

    pub fn vouch_for(&self, beneficiary: String) -> Result<SignedInfo, PushError> {
        self.sign_payload(Voucher {
            reason: Some(1),
            beneficiary: Some(beneficiary),
            sponsor: Some(self.identifier.clone()),
        }, "TPPB.Voucher")
    }

    fn share_tlks<T: HasPublic>(&self, keys: &[CuttlefishSerializedKey], peer: &str, peer_key: &EcKey<T>) -> Result<Vec<TlkShare>, PushError> {
        let mut bnref = BigNumContext::new()?;

        let mut shares: Vec<TlkShare> = vec![];
        for share in keys {
            // encrypt it with our key
            let ciphertext = IESCiphertext::new(peer_key, &share.encode_to_vec())?;
            let raw: HashMap<String, Value> = plist::from_value(&plist::to_value(&ciphertext)?)?;
            let wrapped_key = plist_to_bin(&KeyedArchive::archive(raw)?)?;
            let mut share = TlkShare {
                service: Some(share.zone_name().to_string()),
                curve: Some(4),
                epoch: Some(1),
                key_id: Some(share.uuid().to_string()),
                poisoned: None,
                receiver: Some(peer.to_string()),
                receiver_public_encryption_key: Some(base64_encode(&peer_key.public_key().to_bytes(&peer_key.group(), PointConversionForm::UNCOMPRESSED, &mut bnref)?)),
                sender: Some(self.identifier.clone()),
                signature: None,
                version: None,
                wrapped_key: Some(base64_encode(&wrapped_key))
            };

            share.signature = Some(base64_encode(&self.sign_bytes_dig(KeystoreDigest::Sha256, &[
                &0u64.to_le_bytes()[..], // version
                share.receiver.as_ref().unwrap().as_bytes(),
                share.sender.as_ref().unwrap().as_bytes(),
                &base64_decode(share.wrapped_key.as_ref().unwrap()),
                &share.curve.as_ref().unwrap().to_le_bytes()[..],
                &share.epoch.as_ref().unwrap().to_le_bytes()[..],
                &0u64.to_le_bytes()[..], // poisoned
            ].concat())?));

            shares.push(share);
        }
        Ok(shares)
    }

    fn print_trust(&self) {
        info!("Peer {} clique trust state:", self.identifier);
        info!("");

        info!("Included Peers:");
        for included in &self.current_state.includeds {
            info!("{included}");
        }

        info!("");
        info!("Excluded Peers:");
        for excluded in &self.current_state.excludeds {
            info!("{excluded}");
        }
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct SerializableRecord(#[serde(serialize_with = "proto_serialize", deserialize_with = "proto_deserialize")] pub Record);

#[derive(Clone, Serialize, Deserialize)]
#[serde(transparent)]
struct KeychainKeyStore(Vec<CloudKey>);
impl KeychainKeyStore {
    fn store_key(&mut self, key: CloudKey) {
        self.0.retain(|t| t.keyclass != key.keyclass || t.zone_name != key.zone_name);
        self.0.push(key);
    }

    pub fn get_key(&self, zone: &str, class: &str) -> Option<&CloudKey> {
        self.0.iter().find(|k| k.zone_name == zone && k.keyclass == class)
    }

    pub fn get_key_id(&self, uuid: &str) -> Option<&CloudKey> {
        self.0.iter().find(|k| k.uuid == uuid)
    }

    fn has_zone(&self, zone: &str) -> bool {
        self.0.iter().any(|k| k.zone_name == zone)
    }
}
#[derive(Clone, Serialize, Deserialize, Default)]
pub struct SavedKeychainZone {
    pub change_tag: Option<Data>,
    pub keys: HashMap<String, Dictionary>,
    pub current_keys: HashMap<String, String>,
}

impl SavedKeychainZone {
    pub fn get_current_key(&self, name: &str) -> Option<&Dictionary> {
        self.current_keys.get(name).and_then(|k| self.keys.get(k))
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct CurrentBottle {
    bottle_id: String,
    #[serde(serialize_with = "bin_serialize", deserialize_with = "bin_deserialize")]
    escrowed_signing_key: Vec<u8>,
    bottle: EscrowBottle,
}

impl CurrentBottle {
    pub fn save(&self, dsid: &str) -> Result<Vec<u8>, PushError> {
        let key = AesKeystoreKey::ensure(&format!("keychain:escrow-backup-key:{}", dsid), 256, KeystoreAccessRules {
            block_modes: vec![EncryptMode::Gcm],
            can_encrypt: true,
            can_decrypt: true,
            ..Default::default()
        })?;

        Ok(key.encrypt(&plist_to_bin(self)?, &mut EncryptMode::Gcm)?)
    }

    pub fn restore(data: &[u8], dsid: &str) -> Result<Self, PushError> {
        let result = AesKeystoreKey(format!("keychain:escrow-backup-key:{}", dsid)).decrypt(data, &EncryptMode::Gcm)?;
        Ok(plist::from_bytes(&result)?)
    }
}

/// What `fetch_shares_for` got: the keys from the shares it could verify, and the zones of the
/// shares it skipped because they failed their signature check.
pub struct FetchedTlkShares {
    pub keys: Vec<CuttlefishSerializedKey>,
    pub unverified_zones: Vec<String>,
}

/// What one zone's recoverable shares gave us.
struct OpenedView {
    /// Empty unless the zone is usable: a TLK that opens none of its class keys is left out.
    keys: Vec<CuttlefishSerializedKey>,
    /// The first share skipped because its signature didn't verify, if any.
    signature_failure: Option<PushError>,
    /// The first share that verified but couldn't be opened, if any.
    open_failure: Option<PushError>,
}

/// Opens the shares of every zone. A zone we can't open is no reason to lose the others, so an error
/// comes back only when no zone gave a key.
fn open_recoverable_views(views: &[CuttlefishRecoverableTlkShare], peers: &HashMap<String, EncodedPeer>, encryption_key: &impl KeystoreDeriveKey) -> Result<FetchedTlkShares, PushError> {
    let mut keys = vec![];
    let mut unverified_zones = vec![];
    let mut signature_failure = None;
    let mut open_failure = None;
    for view in views {
        let opened = open_recoverable_view(view, peers, encryption_key);
        if opened.keys.is_empty() && opened.signature_failure.is_some() {
            unverified_zones.push(view.service().to_string());
        }
        signature_failure = signature_failure.or(opened.signature_failure);
        open_failure = open_failure.or(opened.open_failure);
        keys.extend(opened.keys);
    }

    // With nothing usable, the error says more than an empty list would.
    if keys.is_empty() {
        if let Some(e) = signature_failure.or(open_failure) {
            return Err(e);
        }
    }
    Ok(FetchedTlkShares { keys, unverified_zones })
}

/// Opens every TLK share Apple sent for one zone, and unwraps the zone's class keys with them.
/// A zone can have several shares, for instance from different peers. Like CKKS, each is checked on
/// its own, and one we can't use is skipped: it must not cost us the zone's other shares.
fn open_recoverable_view(view: &CuttlefishRecoverableTlkShare, peers: &HashMap<String, EncodedPeer>, encryption_key: &impl KeystoreDeriveKey) -> OpenedView {
    let mut tlks: Vec<CuttlefishSerializedKey> = vec![];
    let mut signature_failure = None;
    let mut open_failure = None;

    info!("Entering on key {}", view.service());
    if view.share.is_empty() {
        warn!("Missing key!");
    }
    for share_record in &view.share {
        let record_fields = &share_record.inner.as_ref().unwrap().record_field;
        let item = CuttlefishTlkShare::from_record(record_fields);

        let Some(sending_peer) = peers.get(&item.sender) else {
            warn!("missing sender {} in state! {:?}", item.sender, peers.keys().collect::<Vec<_>>());
            continue
        };
        if let Err(e) = sending_peer.verify_signature_dig(MessageDigest::sha256(), &item.data_for_signing(record_fields), &base64_decode(&item.signature)) {
            // Names only: the values are key material. The names show which field a mismatch came from.
            let names: Vec<_> = record_fields.iter().filter_map(|f| f.identifier.as_ref()?.name.as_deref()).collect();
            warn!("Skipping TLK share for {}: it failed its signature check ({e}); record fields {:?}", view.service(), names);
            signature_failure.get_or_insert(e);
            continue;
        }

        match item.open(encryption_key) {
            // Our own joins share the class keys too. Those can be older than the zone's viewkeys, and
            // would replace them in the key store.
            Ok(key) if key.keyclass() != "tlk" => {},
            // Several peers usually share the same TLK.
            Ok(tlk) => if !tlks.iter().any(|known| known.uuid == tlk.uuid) {
                tlks.push(tlk);
            },
            Err(e) => {
                warn!("Skipping TLK share for {}: it verified but couldn't be opened ({e})", view.service());
                open_failure.get_or_insert(e);
            }
        }
    }

    if tlks.is_empty() {
        return OpenedView { keys: vec![], signature_failure, open_failure };
    }

    let mut keys = vec![];
    if let Some(viewkeys) = &view.viewkeys {
        for key in [&viewkeys.class_a, &viewkeys.class_b].into_iter().flatten() {
            let record = key.inner.as_ref().unwrap();
            let key2 = CuttlefishSyncKey::from_record(&record.record_field);
            let wrapped = base64_decode(&key2.wrappedkey);
            // A zone that rolled its TLK can still have shares of the old one, which doesn't open these.
            let Some((idx, rawkey)) = tlks.iter().enumerate().find_map(|(idx, tlk)| Some((idx, SivKey(tlk.key().to_vec()).try_decrypt(&wrapped)?))) else {
                warn!("No TLK we hold for {} opens its {} key", view.service(), key2.class);
                continue;
            };
            keys.push(CuttlefishSerializedKey {
                uuid: Some(record.record_identifier.as_ref().unwrap().value.as_ref().unwrap().name().to_string()),
                zone_name: tlks[idx].zone_name.clone(),
                keyclass: Some(key2.class),
                key: Some(rawkey),
            });
            // The key store keeps the last TLK it is given for a zone, so the one in use goes last.
            let current = tlks.remove(idx);
            tlks.push(current);
        }
        // Only replaced TLKs. Keeping one would make the zone look like it has its keys, and
        // sync_keychain would never ask for the shares again.
        if keys.is_empty() && (viewkeys.class_a.is_some() || viewkeys.class_b.is_some()) {
            tlks.clear();
        }
    } else {
        warn!("Missing viewkeys!");
    }
    keys.extend(tlks);
    OpenedView { keys, signature_failure, open_failure }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct KeychainClientState {
    pub dsid: String,
    adsid: String,
    host: String,
    state_token: Option<String>,
    state: HashMap<String, EncodedPeer>,
    pub user_identity: Option<KeychainUserIdentity<EcKeystoreKey>>,
    #[serde(serialize_with = "bin_serialize_opt_vec", deserialize_with = "bin_deserialize_opt_vec", default)]
    current_bottle: Option<Vec<u8>>,
    keystore: KeychainKeyStore,
    pub items: HashMap<String, SavedKeychainZone>,
    // Zones left without a key because the only TLK shares we were sent for them failed their
    // signature check. Kept so a missing class key can say why (see get_class_key).
    #[serde(default)]
    unverified_share_zones: HashSet<String>,
}

fn escrow_anisette_headers(mut headers: HashMap<String, String>, service_info: String) -> HashMap<String, String> {
    let identity = &headers["X-Mme-Client-Info"];
    if identity.contains("<Android;") { return headers; }
    // A native generator's model/OS must survive FakeIOSConfig. Only the
    // application component changes from akd to the escrow service (sbd).
    let service_info = if identity.contains("<macOS;") || identity.contains("<Mac OS X;") {
        match (identity.rsplit_once("> <"), service_info.rsplit_once("> <")) {
            (Some((platform, _)), Some((_, application))) => format!("{platform}> <{application}"),
            _ => identity.clone(),
        }
    } else { service_info };
    headers.insert("X-Mme-Client-Info".to_string(), service_info);
    headers
}

impl KeychainClientState {
    pub fn new(dsid: String, adsid: String, delegate: &MobileMeDelegateResponse) -> Option<KeychainClientState> {
        Some(KeychainClientState {
            dsid,
            adsid,
            host: delegate.config.get("com.apple.Dataclass.KeychainSync")?.as_dictionary().unwrap().get("escrowProxyUrl")?.as_string().unwrap().to_string(),
            state_token: None,
            state: HashMap::new(),
            user_identity: None,
            current_bottle: None,
            keystore: KeychainKeyStore(vec![]),
            items: HashMap::new(),
            unverified_share_zones: HashSet::new(),
        })
    }

    // `escrow_proxy_url` is a full URL (as `new` above takes it from `escrowProxyUrl`), not a bare
    // host: it is used as a prefix in `format!("{}/escrowproxy/api/...")`, so a schemeless value
    // fails far from here with reqwest's `RelativeUrlWithoutBase`.
    pub fn new_with_host(dsid: String, adsid: String, escrow_proxy_url: String) -> KeychainClientState {
        KeychainClientState {
            dsid,
            adsid,
            host: escrow_proxy_url,
            state_token: None,
            state: HashMap::new(),
            user_identity: None,
            current_bottle: None,
            keystore: KeychainKeyStore(vec![]),
            items: HashMap::new(),
            unverified_share_zones: HashSet::new(),
        }
    }

    // A zone whose TLK share we skipped (it failed its signature check) or were never sent has no
    // class key, so nothing can be saved into it. That is an error for the caller, not a panic.
    // The reason matters to the caller: only a skipped share is a signature fault, and a zone with
    // no share at all may be one Find My never needed.
    pub fn get_class_key(&self, zone: &str, class: &str) -> Result<&CloudKey, PushError> {
        self.keystore.get_key(zone, class).ok_or_else(|| PushError::ZoneKeyMissing {
            zone: zone.to_string(),
            reason: if self.unverified_share_zones.contains(zone) {
                ZoneKeyMissingReason::ShareFailedSignature
            } else {
                ZoneKeyMissingReason::NoShare
            },
        })
    }

    // Records the zones whose shares fetch_shares_for skipped, unless a share from another peer
    // already gave the zone a key.
    fn note_unverified_shares(&mut self, zones: &[String]) {
        for zone in zones {
            if !self.keystore.has_zone(zone) {
                self.unverified_share_zones.insert(zone.clone());
            }
        }
    }

    // filter out custodian recovery keys
    pub fn peers(&self) -> impl Iterator<Item = &EncodedPeer> {
        self.state.values().filter(|v| v.0.dynamic_info.is_some())
    }

    // note - each call talks to keystore and may talk to a HSM
    pub fn get_cloudkey_access_key(&self) -> Result<SivKey, PushError> {
        Ok(SivKey(keystore().ensure_secret(&format!("keychain:cloudkey-access-key:{}", self.dsid), 64)?))
    }

    // note - each call talks to keystore and may talk to a HSM
    pub fn get_keychain_access_key(&self) -> Result<SivKey, PushError> {
        Ok(SivKey(keystore().ensure_secret(&format!("keychain:access-key:{}", self.dsid), 64)?))
    }

    pub fn get_data(&self, entry: &Dictionary) -> Result<Option<Vec<u8>>, PushError> {
        Ok(if let Some(Value::Data(d)) = entry.get("v_Data") {
            Some(d.clone())
        } else if let Some(Value::Data(d)) = entry.get("v_Data_Encrypted") {
            Some(self.get_keychain_access_key()?.decrypt(d))
        } else { None })
    }
}

pub const KEYCHAIN_ZONES: &[&str] = &[
    "AutoUnlock",
    "SecureObjectSync",
    "SE-PTC",
    "Engram",
    "ProtectedCloudStorage",
    "Mail",
    "LimitedPeersAllowed",
    "Contacts",
    "WiFi",
    "Home",
    "Groups",
    "CreditCards",
    "Photos",
    "Manatee",
    "ApplePay",
    "Passwords",
    "Backstop",
    "MFi",
    "Applications",
    "DevicePairing",
    "SE-PTA",
    "Health",
];

#[derive(Serialize, Deserialize, Debug)]
#[serde(rename_all = "camelCase")]
pub struct EscrowMetadata {
    pub serial: String,
    pub build: String,
    #[serde(default)]
    pub passcode_generation: u32,
    #[serde(rename = "com.apple.securebackup.timestamp")]
    pub timestamp: String,
    #[serde(rename = "bottleID")]
    pub bottle_id: String,
    #[serde(rename = "ClientMetadata")]
    pub client_metadata: Value,
    #[serde(rename = "escrowedSPKI")]
    pub escrowed_spki: Data,
    #[serde(rename = "SecureBackupUsesMultipleiCSCs")]
    pub multiple_icsc: bool,
}

#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "PascalCase")]
struct EscrowBottle {
    bottled_peer_entropy: Data,
    #[serde(rename = "com.apple.securebackup.timestamp")]
    timestamp: String,
    backup_version: String,
}

impl EscrowBottle {
    fn new() -> Self {
        let now = Utc::now();
        let formatted_time = now.format("%Y-%m-%d %H:%M:%S").to_string();

        Self {
            bottled_peer_entropy: rand::random::<[u8; 72]>().to_vec().into(),
            timestamp: formatted_time,
            backup_version: "1".to_string(),
        }
    }

    fn derive_key(&self, adsid: &str) -> [u8; 32] {
        let hk = Hkdf::<Sha384>::new(Some(adsid.as_bytes()), self.bottled_peer_entropy.as_ref());
        let mut result = [0u8; 32];
        hk.expand("Escrow Symmetric Key".as_bytes(), &mut result).unwrap();
        result
    }

    fn derive_ec_key(&self, adsid: &str, tag: &[u8]) -> Result<EcKey<Private>, PushError> {
        let hk = Hkdf::<Sha384>::new(Some(adsid.as_bytes()), self.bottled_peer_entropy.as_ref());
        let mut result = [0u8; 56];
        hk.expand(tag, &mut result).unwrap();

        // FIPS 186-4 B.5.1 Extra Random Bits Method
        let entropy = BigNum::from_slice(&result)?;

        let mut context = BigNumContext::new()?;
        let mut order = BigNum::new()?;
        
        let curve = EcGroup::from_curve_name(Nid::SECP384R1)?;
        curve.order(&mut order, &mut context)?;
        order.clear_bit(0)?; // subtract 1, order is always prime, and primes are not divisble by 2


        
        let mut reduced: BigNum = BigNum::new()?;
        reduced.nnmod(&entropy, &order, &mut context)?;

        reduced.add_word(1)?;


        let mut pub_point = EcPoint::new(&curve)?;
        pub_point.mul_generator(&curve, &reduced, &context)?;

        Ok(EcKey::from_private_components(&curve, &reduced, &pub_point)?)
    }

    fn derive_signing_key(&self, adsid: &str) -> Result<EcKey<Private>, PushError> {
        self.derive_ec_key(adsid, "Escrow Signing Private Key".as_bytes())
    }

    fn derive_encryption_key(&self, adsid: &str) -> Result<EcKey<Private>, PushError> {
        self.derive_ec_key(adsid, "Escrow Encryption Private Key".as_bytes())
    }
}

impl<P: AnisetteProvider> KeychainClient<P> {

    pub async fn get_container(&self) -> Result<Arc<CloudKitOpenContainer<'static, P>>, PushError> {
        let mut locked = self.container.lock().await;
        if let Some(container) = &*locked {
            return Ok(container.clone())
        }
        *locked = Some(Arc::new(CUTTLEFISH_CONTAINER.init(self.client.clone()).await?));
        return Ok(locked.clone().unwrap())
    }

    pub async fn get_security_container(&self) -> Result<Arc<CloudKitOpenContainer<'static, P>>, PushError> {
        let mut locked = self.security_container.lock().await;
        if let Some(container) = &*locked {
            return Ok(container.clone())
        }
        *locked = Some(Arc::new(SECURITYD_CONTAINER.init(self.client.clone()).await?));
        return Ok(locked.clone().unwrap())
    }

    async fn invoke_cuttlefish<T: prost::Message, R: prost::Message + Default>(&self, method: &str, body: T) -> Result<R, PushError> {
        let response = self.get_container().await?.perform(&CloudKitSession::new(), FunctionInvokeOperation::new("Cuttlefish".to_string(), method.to_string(), body.encode_to_vec())).await?;
        Ok(R::decode(&response[..])?)
    }

    pub async fn is_in_clique(&self) -> bool {
        let _ = self.sync_trust().await;
        self.state.read().await.user_identity.as_ref().map(|u| u.is_in_clique()).unwrap_or(false)
    }

    async fn sync_changes(&self) -> Result<(), PushError> {
        let mut token = self.state.read().await.state_token.clone();

        loop {
            let result = self.invoke_cuttlefish("fetchChanges", CuttlefishFetchChangesRequest {
                sync_token: token
            }).await;
            let changes: CuttlefishFetchChangesResponse = match result {
                Ok(changes) => changes,
                Err(PushError::CloudKitError(e)) => {
                    info!("result {e:?}");
                    if matches!(&e.error, Some(error) if error.error_description() == ".changeTokenExpired") {
                        info!("Change token reset, locking");
                        // someone reset our clique...
                        let mut lock = self.state.write().await;
                        info!("Change token reset, locked");
                        lock.state_token = None;
                        lock.state.clear();
                        self.invoke_cuttlefish("fetchChanges", CuttlefishFetchChangesRequest {
                            sync_token: None
                        }).await?
                    } else { return Err(PushError::CloudKitError(e)) }
                }
                Err(e) => return Err(e),
            };

            let CuttlefishFetchChangesResponse { changes: Some(changes) } = changes else { return Ok(()) };

            let mut state = self.state.write().await;
            token = changes.sync_token.clone();
            if changes.changes.is_empty() {
                state.state_token = changes.sync_token.clone();
                break;
            }

            self.apply_changes(changes, &mut state);

        }

        Ok(())
    }

    pub async fn delete_keychain(&self, uuid: &str, zone: &str) -> Result<(), PushError> {
        let security_container = self.get_security_container().await?;
        let record_zone = security_container.private_zone(zone.to_string());

        security_container.perform(&CloudKitSession::new(), DeleteRecordOperation::new(record_identifier(record_zone, uuid))).await?;

        let mut state = self.state.write().await;
        let zone = state.items.entry(zone.to_string()).or_default();
        zone.keys.remove(uuid);

        (self.update_state)(&state);

        Ok(())
    }
    
    pub async fn insert_keychain(&self, uuid: &str, zone: &str, class: &str, mut dict: Dictionary, pcs: Option<&PCSMeta>, associated_tag: Option<&str>) -> Result<(), PushError> {
        let security_container = self.get_security_container().await?;

        let mut state = self.state.write().await;
        let key = state.get_class_key(zone, class)?;

        let record_zone = security_container.private_zone(zone.to_string());

        let data = self.config.get_register_meta().os_version;
        let mut item = data.split(",");
        let meta = format!("{} {} ({})", item.next().unwrap(), item.next().unwrap(), item.next().unwrap());

        debug!("Insert key uuid {uuid}");
        let mut item = CuttlefishEncItem {
            gen: 0,
            pcspublickey: pcs.map(|p| p.pcspublickey.clone()),
            pcspublicidentity: pcs.map(|p| p.pcspublicidentity.clone()),
            pcsservice: pcs.map(|p| p.pcsservice),
            uploadver: meta,
            encver: 2,
            parentkeyref: Reference {
                r#type: Some(reference::Type::Validating as i32),
                record_identifier: Some(record_identifier(record_zone.clone(), &key.uuid)),
            },
            ..Default::default()
        };

        item.encrypt(&uuid, &key.decode(&state.get_cloudkey_access_key()?), dict.clone())?;

        let mut ops = vec![SaveRecordOperation::new(
                record_identifier(record_zone.clone(), &uuid), item, None, true)];

        if let Some(tag) = associated_tag {
            ops.push(SaveRecordOperation::new(record_identifier(record_zone.clone(), tag), CuttlefishCurrentItem {
                item: Reference {
                    r#type: Some(reference::Type::Weak as i32),
                    record_identifier: Some(record_identifier(record_zone.clone(), &uuid)),
                }
            }, None, true));
        }
        
        security_container.perform_operations_checked(&CloudKitSession::new(), &ops, IsolationLevel::Zone).await?;
        

        encrypt_entry(&mut dict, &state.get_keychain_access_key()?);
        
        let zone = state.items.entry(zone.to_string()).or_default();
        if let Some(tag) = associated_tag {
            zone.current_keys.insert(tag.to_string(), uuid.to_string());
        }

        zone.keys.insert(uuid.to_string(), dict);

        (self.update_state)(&state);
        
        Ok(())
    }

    pub async fn sync_keychain(&self, zones: &[&str]) -> Result<(), PushError> {
        if !self.is_in_clique().await {
            return Err(PushError::NotInClique)
        }

        // A share we couldn't verify is skipped, so a zone can be left without a key. Ask for the
        // shares again until it has one, rather than only when the key store is empty.
        let state = self.state.read().await;
        if zones.iter().any(|zone| !state.keystore.has_zone(zone)) {
            let had_keys = !state.keystore.0.is_empty();
            let shares = self.fetch_shares_for(state.user_identity.as_ref().unwrap()).await;
            drop(state);
            match shares {
                Ok(shares) => {
                    self.store_keys(&shares.keys).await?;
                    self.note_unverified_shares(&shares.unverified_zones).await;
                }
                // The zones we already hold keys for can still sync.
                Err(e) if had_keys => warn!("Couldn't refetch TLK shares for a zone without a key: {e}"),
                Err(e) => return Err(e),
            }
        } else {
            drop(state);
        }

        let security_container = self.get_security_container().await?;

        let mut state = self.state.write().await;
        let mut result = FetchRecordChangesOperation::do_sync(&security_container, &zones.iter()
            .map(|zone| (security_container.private_zone(zone.to_string()), state.items.get(*zone).and_then(|z| z.change_tag.clone()).map(|z| z.into()))).collect::<Vec<_>>(), &ALL_ASSETS).await;
        if should_reset(result.as_ref().err()) {
            state.items.clear();
            result = FetchRecordChangesOperation::do_sync(&security_container, &zones.iter()
            .map(|zone| (security_container.private_zone(zone.to_string()), state.items.get(*zone).and_then(|z| z.change_tag.clone()).map(|z| z.into()))).collect::<Vec<_>>(), &ALL_ASSETS).await;
        }
        let item = result?;

        let state = &mut *state;
        let cloudkey_access = state.get_cloudkey_access_key()?;
        let keychain_access = state.get_keychain_access_key()?;

        for (zone, (_, changes, change)) in zones.iter().zip(item.into_iter()) {
            let saved_keychain_zone = state.items.entry(zone.to_string()).or_default();
            // An item whose key we don't have yet must come back on the next sync, so the zone
            // keeps its old change tag until every item in it has decrypted.
            let mut missing_key = false;
            for change in changes {
                let identifier = change.identifier.as_ref().unwrap().value.as_ref().unwrap().name().to_string();
                let Some(record) = change.record else {
                    saved_keychain_zone.keys.remove(&identifier);
                    saved_keychain_zone.current_keys.remove(&identifier);
                    continue
                };
                if record.r#type.as_ref().unwrap().name() == CuttlefishEncItem::record_type() {
                    let item = CuttlefishEncItem::from_record(&record.record_field);
                    let mut decoded = match item.decrypt(&identifier, &record, &state.keystore, &cloudkey_access) {
                        Ok(decoded) => decoded,
                        Err(e) => {
                            warn!("Couldn't decrypt {}: {e}", identifier);
                            missing_key |= matches!(e, PushError::DecryptionKeyNotFound(_));
                            continue;
                        }
                    };

                    encrypt_entry(&mut decoded, &keychain_access);
                    saved_keychain_zone.keys.insert(identifier, decoded);
                } else if record.r#type.as_ref().unwrap().name() == CuttlefishCurrentItem::record_type() {
                    let item = CuttlefishCurrentItem::from_record(&record.record_field);
                    let record = item.item.record_identifier.as_ref().unwrap().value.as_ref().unwrap().name().to_string();

                    saved_keychain_zone.current_keys.insert(identifier, record);
                }
            }
            if missing_key {
                warn!("Keeping the old change tag for {zone} until its missing keys arrive");
            } else {
                saved_keychain_zone.change_tag = change.map(|i| i.into());
            }
        }

        (self.update_state)(&state);
        
        Ok(())
    }

    pub fn apply_changes(&self, changes: CuttlefishChanges, state: &mut KeychainClientState) {
        state.state_token = changes.sync_token;
        for change in changes.changes {
            if let Some(add) = change.add {
                state.state.insert(add.hash.clone().unwrap(), EncodedPeer(add));
            }
        }
        (self.update_state)(&state);
    }

    pub async fn create_subscriptions(&self) -> Result<(), PushError> {
        let security = self.get_security_container().await?;      
        let mut subscriptions = vec![];
        for zone in KEYCHAIN_ZONES {
            let mut zone_identifier = security.private_zone(zone.to_string());
            zone_identifier.environment = Some(ContainerEnvironment::Production as i32);
            subscriptions.push(CreateSubscriptionOperation(CreateSubscriptionRequest {
                subscription: Some(Subscription {
                    identifier: Some(Identifier { 
                        name: Some(format!("zone:{}", zone)), 
                        r#type: Some(cloudkit_proto::identifier::Type::Subscription.into())
                    }),
                    evaulation_type: Some(2),
                    zone_identifier: Some(zone_identifier),
                    ..Default::default()
                })
            }))
        }
        // ignore inner results, assume that it was created or maybe zone didn't exist but who cares
        security.perform_operations(&CloudKitSession::new(), &subscriptions, IsolationLevel::Zone).await?;
        Ok(())
    }

    pub async fn reset_clique(&self, device_password: &[u8]) -> Result<(), PushError> {

        let response: CuttlefishFetchViableBottleResponse = self.invoke_cuttlefish("fetchViableBottles", CuttlefishFetchViableBottleRequest {
            filter: Some(1),
            metrics: Some(vec![])
        }).await?;

        for bottle in response.valid {
            // not valid anymore lmao
            self.delete(bottle.id()).await?;
        }

        let private = self.new_user_identity(true).await?;

        let data = self.config.get_register_meta().os_version;
        let mut item = data.split(",");
        let meta = format!("{} {} ({})", item.next().unwrap(), item.next().unwrap(), item.next().unwrap());

        let mut shares: Vec<CuttlefishSerializedKey> = vec![];
        let mut viewkeys: Vec<ViewKeys> = vec![];
        let mut delete_ops = vec![];

        let security = self.get_security_container().await?;        
        let mut state = self.state.write().await;

        let access_key = state.get_cloudkey_access_key()?;

        for zone in KEYCHAIN_ZONES {
            let tlk_id = Uuid::new_v4().to_string().to_uppercase();
            let class_a_id = Uuid::new_v4().to_string().to_uppercase();
            let class_c_id = Uuid::new_v4().to_string().to_uppercase();
            let tlk: [u8; 64] = rand::random();
            let class_a: [u8; 64] = rand::random();
            let class_c: [u8; 64] = rand::random();
            let tlk_key = SivKey(tlk.to_vec());

            viewkeys.push(ViewKeys {
                service: Some(zone.to_string()), 
                top_level_key: Some(ViewKey {
                    key_id: Some(tlk_id.clone()),
                    top_level_key_id: Some(tlk_id.clone()),
                    key: Some(base64_encode(&tlk_key.encrypt(&tlk))),
                    key_number: None,
                    harware: Some(meta.clone()),
                }), 
                class_a: Some(ViewKey {
                    key_id: Some(class_a_id.clone()),
                    top_level_key_id: Some(tlk_id.clone()),
                    key: Some(base64_encode(&tlk_key.encrypt(&class_a))),
                    key_number: Some(1),
                    harware: Some(meta.clone()),
                }), 
                class_c: Some(ViewKey {
                    key_id: Some(class_c_id.clone()),
                    top_level_key_id: Some(tlk_id.clone()),
                    key: Some(base64_encode(&tlk_key.encrypt(&class_c))),
                    key_number: Some(2),
                    harware: Some(meta.clone()),
                }), 
                old_top_level_key: None
            });

            state.keystore.0.push(CloudKey {
                uuid: tlk_id.clone(),
                zone_name: zone.to_string(),
                keyclass: "tlk".to_string(),
                key: EncryptedCloudKey::new(&tlk_key, &access_key),
            });
            state.keystore.0.push(CloudKey {
                uuid: class_a_id.clone(),
                zone_name: zone.to_string(),
                keyclass: "classA".to_string(),
                key: EncryptedCloudKey::new(&SivKey(class_a.to_vec()), &access_key),
            });
            state.keystore.0.push(CloudKey {
                uuid: class_c_id.clone(),
                zone_name: zone.to_string(),
                keyclass: "classC".to_string(),
                key: EncryptedCloudKey::new(&SivKey(class_c.to_vec()), &access_key),
            });

            shares.push(CuttlefishSerializedKey {
                uuid: Some(tlk_id.clone()),
                zone_name: Some(zone.to_string()),
                keyclass: Some("tlk".to_string()),
                key: Some(tlk_key.0),
            });
            delete_ops.push(ZoneDeleteOperation::new(security.private_zone(zone.to_string())));
        }

        drop(state);


        (|| async {
            (|| async { security.perform_operations_checked(&CloudKitSession::new(), &delete_ops, IsolationLevel::Zone).await })
                .retry(&ConstantBuilder::default()
                .with_delay(Duration::ZERO)
                .with_max_times(3))
                .notify(|err: &PushError, _dur: Duration| {
                    println!("erasing keys {:?}", err);
            }).await?;

            let _: CuttlefishResetResponse = self.invoke_cuttlefish("reset", CuttlefishResetRequest {
                reason: Some(3),
            }).await?;

            self.join_clique(device_password, &private, None, &shares, viewkeys.clone()).await?;
            let _ = self.create_subscriptions().await;
            Ok(())
        })
            .retry(&ConstantBuilder::default()
            .with_delay(Duration::ZERO)
            .with_max_times(2))
            .notify(|err: &PushError, _dur: Duration| {
                println!("resetting clique {:?}", err);
            }).await?;

        Ok(())
    }

    pub async fn sync_trust(&self) -> Result<(), PushError> {
        self.sync_changes().await?;

        info!("Syncing trust!");

        let mut state = self.state.write().await;
        if state.user_identity.is_none() {
            info!("No user identity!");
            return Ok(())
        }

        if !state.state.contains_key(&state.user_identity.as_ref().unwrap().identifier) {
            info!("We are not in the clique!");
            state.user_identity.as_mut().unwrap().current_state = PeerDynamicInfo {
                clock: Some(0),
                ..Default::default()
            };
            return Ok(());
        }

        if self.fast_forward_trust(&mut state)? {
            let identity = state.user_identity.as_ref().unwrap();
            if let CuttlefishUpdateTrustResponse { changes: Some(changes) } = self.invoke_cuttlefish("updateTrust", CuttlefishUpdateTrustRequest {
                restore_point: state.state_token.clone(),
                peer_id: Some(identity.identifier.clone()),
                dynamic_info: Some(identity.sign_payload(identity.current_state.clone(), "TPPB.PeerDynamicInfo")?),
                ..Default::default()
            }).await? {
                self.apply_changes(changes, &mut state);
            }
            info!("Clique updated!");
        }

        state.user_identity.as_ref().unwrap().print_trust();

        Ok(())
    }

    // apply updates to our trust list
    fn fast_forward_trust(&self, state: &mut KeychainClientState) -> Result<bool, PushError> {
        // sync up our identity
        let mut current_state = state.user_identity.as_ref().unwrap().current_state.clone();

        let mut forward = state.peers()
                .filter_map(|d| Some((d.clone(), d.get_dynamic_info().ok()?)))
                .filter(|d| d.1.clock() > current_state.clock()) // peers with newer info
                .collect::<Vec<_>>();
        forward.sort_by_key(|d| d.1.clock());

        let mut modified = false;

        for (peer, trust) in forward {
            if !current_state.includeds.contains(&peer.0.hash.as_ref().unwrap()) {
                let mut has_valid_voucher = false;
                // did they use a voucher?
                if let Some((voucher, signed)) = peer.get_voucher_unchecked()? {
                    if let Some(sponsor) = state.state.get(voucher.sponsor()) {
                        if current_state.includeds.contains(&voucher.sponsor().to_string()) && // do we trust the sponsor
                            sponsor.validate_voucher(&signed).is_ok() && // did they actually vouch
                            voucher.beneficiary() == peer.0.hash.as_ref().unwrap() && // for the peer?
                            !current_state.excludeds.contains(&voucher.beneficiary().to_string()) { // and they weren't kicked out
                            has_valid_voucher = true;
                            info!("Trusting new peer {} on voucher from {}", voucher.beneficiary(), voucher.sponsor());
                        }
                    }
                }
                if !has_valid_voucher {
                    warn!("Ignoring trust update from excluded peer {}", peer.0.hash.as_ref().unwrap());
                    continue;
                }
            }
            info!("Applying trust update {} from {}", trust.clock(), peer.0.hash.as_ref().unwrap());
            for allowed in &trust.includeds {
                if current_state.includeds.contains(allowed) { continue }
                current_state.includeds.push(allowed.clone());
                info!("Adding new trusted peer {}", allowed);
                modified = true;
            }

            for excluded in &trust.excludeds {
                if current_state.excludeds.contains(excluded) { continue }
                if current_state.includeds.contains(excluded) {
                    current_state.includeds.retain(|a| a != excluded);
                }
                current_state.excludeds.push(excluded.clone());
                info!("Excluding peer {}", excluded);
                modified = true;
            }
            current_state.clock = trust.clock;
        }

        state.user_identity.as_mut().unwrap().current_state = current_state;
        (self.update_state)(&state);
        Ok(modified)
    }

    pub async fn get_viable_bottles(&self) -> Result<Vec<(EscrowData, EscrowMetadata)>, PushError> {
        fn metadata_shape(value: &Value) -> String {
            fn value_type(value: &Value) -> &'static str {
                match value {
                    Value::Array(_) => "array",
                    Value::Dictionary(_) => "dictionary",
                    Value::Boolean(_) => "boolean",
                    Value::Data(_) => "data",
                    Value::Date(_) => "date",
                    Value::Real(_) => "real",
                    Value::Integer(_) => "integer",
                    Value::String(_) => "string",
                    Value::Uid(_) => "uid",
                    _ => "unknown",
                }
            }

            match value {
                Value::Dictionary(dict) => dict
                    .iter()
                    .map(|(key, value)| format!("{key}:{}", value_type(value)))
                    .collect::<Vec<_>>()
                    .join(", "),
                other => value_type(other).to_string(),
            }
        }

        #[derive(Deserialize)]
        #[serde(rename_all = "camelCase")]
        struct EscrowMetadataOuter {
            label: String,
            metadata: String,
        }
        
        #[derive(Deserialize)]
        #[serde(rename_all = "camelCase")]
        struct EscrowRecords {
            metadata_list: Vec<EscrowMetadataOuter>,
        }

        let txnuid = Uuid::new_v4().to_string().to_uppercase();
        let EscrowRecords { metadata_list } = self.invoke_escrow(EscrowRequest {
            command: EscrowCommand::Getrecords,
            label: "com.apple.securebackup.record".to_string(),
            transaction_uuid: txnuid.clone(),
            user_action_label: "cdpd: unknown activity".to_string(),
            version: 1,
            ..Default::default()
        }).await?;


        let response: CuttlefishFetchViableBottleResponse = self.invoke_cuttlefish("fetchViableBottles", CuttlefishFetchViableBottleRequest {
            filter: Some(1),
            metrics: Some(vec![])
        }).await?;

        info!(
            "Escrow lookup returned {} metadata record(s) and {} viable Cuttlefish bottle(s)",
            metadata_list.len(),
            response.valid.len()
        );

        let mut bottles = Vec::new();
        let mut missing_metadata = 0;
        let mut invalid_metadata = 0;

        for data in response.valid {
            let Some(meta) = metadata_list.iter().find(|m| m.label == data.id()) else {
                missing_metadata += 1;
                continue;
            };

            let decoded = match base64_decode_checked(&meta.metadata) {
                Ok(decoded) => decoded,
                Err(error) => {
                    warn!("Discarding escrow metadata that is not valid base64: {error}");
                    invalid_metadata += 1;
                    continue;
                }
            };
            match plist::from_bytes::<Value>(&decoded) {
                Ok(value) => match plist::from_value(&value) {
                    Ok(metadata) => bottles.push((data, metadata)),
                    Err(error) => {
                        // Same severity as the sibling arms below: both discard a bottle, and this
                        // shape dump is the only thing that says *why* at default log levels.
                        warn!(
                            "Escrow metadata schema mismatch: {error}; top-level shape: [{}]",
                            metadata_shape(&value)
                        );
                        invalid_metadata += 1;
                    }
                },
                Err(error) => {
                    warn!("Discarding escrow metadata that is not a valid plist: {error}");
                    invalid_metadata += 1;
                }
            }
        }

        if missing_metadata > 0 || invalid_metadata > 0 {
            warn!(
                "Discarded {} bottle(s) without matching escrow metadata and {} bottle(s) with invalid metadata",
                missing_metadata,
                invalid_metadata
            );
        }

        Ok(bottles)
    }

    // returns the keychain identity for the recovered peer
    pub async fn recover_bottle(&self, bottle: &EscrowData, password: &[u8]) -> Result<KeychainUserIdentity<SoftEcKey>, PushError> {
        // Sync changes
        self.sync_changes().await?;


        let outer_bottle = bottle.bottle.as_ref().unwrap();
        let decoded_bottle = OtBottle::decode(Cursor::new(outer_bottle.bottle()))?;

        // Recover from escrow
        let decrypted = self.try_recover_escrow(bottle.id(), password).await?;
        let decoded: EscrowBottle = plist::from_bytes(&decrypted)?;

        let state = self.state.read().await;
        let adsid = state.adsid.clone();
        let mut bnref = BigNumContext::new()?;

        let encryption = decoded.derive_encryption_key(&adsid)?;
        let bottle_ec = EcKey::public_key_from_der(decoded_bottle.escrowed_encryption_key())?;
        if !encryption.public_key().eq(&encryption.group(), bottle_ec.public_key(), &mut bnref)? {
            return Err(PushError::MismatchedEscrowKey("encryption"))
        }

        let signing = decoded.derive_signing_key(&adsid)?;
        let bottle_ec = EcKey::public_key_from_der(decoded_bottle.escrowed_signing_key())?;
        if !signing.public_key().eq(&signing.group(), bottle_ec.public_key(), &mut bnref)? {
            return Err(PushError::MismatchedEscrowKey("signing"))
        }

        let pkey = PKey::from_ec_key(bottle_ec)?;
        let mut verifier = Verifier::new(MessageDigest::sha384(),pkey.as_ref())?;
        verifier.update(outer_bottle.bottle())?;
        if !verifier.verify(outer_bottle.escrowed_key_signature())? {
            return Err(PushError::BadMsg)
        }
        info!("Available as {} {:?}", outer_bottle.peer_id(), state.state.keys().collect::<Vec<_>>());
        let Some(peer) = state.state.get(outer_bottle.peer_id()) else { return Err(PushError::PeerNotFound) };
        peer.verify_signature(outer_bottle.bottle(), outer_bottle.peer_key_signature())?;

        let cipertext = decoded_bottle.ciphertext.as_ref().unwrap();
        let cipher = AesGcm::<Aes256, U32>::new(&decoded.derive_key(&adsid).into());
        let result = cipher.decrypt(Nonce::from_slice(cipertext.initialization_vector()), 
            &*[&cipertext.ciphertext()[..], &cipertext.authentication_code()[..]].concat()).map_err(|_| PushError::AESGCMError)?;

        let decoded = OtInternalBottle::decode(Cursor::new(&result))?;

        let key_group = EcGroup::from_curve_name(Nid::SECP384R1).unwrap();
        
        // reconstruct a keychain identity for our other peer
        Ok(KeychainUserIdentity {
            identifier: outer_bottle.peer_id().to_string(),
            info: peer.0.permanent_info.clone().unwrap(),
            signing_key: SoftEcKey(ec_key_from_apple(decoded.signing_key.as_ref().unwrap().key_data.as_ref().unwrap(), &key_group)),
            encryption_key: SoftEcKey(ec_key_from_apple(decoded.encryption_key.as_ref().unwrap().key_data.as_ref().unwrap(), &key_group)),
            current_state: peer.get_dynamic_info()?,
        })
    }

    pub async fn new_user_identity(&self, reset_state: bool) -> Result<PrivateUserIdentity, PushError> {
        let mut state = self.state.write().await;

        let mut anisette_lock = self.anisette.lock().await;
        let machine_id = anisette_lock.get_headers().await?.get("X-Apple-I-MD-M").unwrap().clone();
        drop(anisette_lock);

        let (identity, private) = KeychainUserIdentity::new(&machine_id, &self.config.get_register_meta().hardware_version)?;
        
        state.current_bottle = None;
        if reset_state {
            state.state = HashMap::new();
            state.state_token = None;
        }
        state.user_identity = Some(identity);
        state.keystore.0.clear();
        state.items.clear();
        (self.update_state)(&state);
        Ok(private)
    }

    async fn derive_trust_from_included_peer(&self, peer_id: &str) -> Result<(), PushError> {
        self.sync_changes().await?;

        let mut state = self.state.write().await;
        info!("Deriving trust from peer {peer_id} {:?}", state.state.keys().collect::<Vec<_>>());
        let Some(included_peer) = state.state.get(peer_id) else { return Err(PushError::PeerNotFound) };

        let dynamic = included_peer.get_dynamic_info()?;

        let current_state = &mut state.user_identity.as_mut().unwrap().current_state;
        current_state.includeds = dynamic.includeds;
        current_state.excludeds = dynamic.excludeds;
        current_state.clock = dynamic.clock;
        (self.update_state)(&state);

        self.fast_forward_trust(&mut state)?;
        info!("Synced Trust!");
        Ok(())
    }

    async fn reset_trust(&self) {
        let mut state = self.state.write().await;
        let current_state = &mut state.user_identity.as_mut().unwrap().current_state;
        current_state.includeds = vec![];
        current_state.excludeds = vec![];
        current_state.clock = Some(0);
        (self.update_state)(&state);
    }

    pub async fn fetch_shares_for(&self, user: &KeychainUserIdentity<impl KeystoreDeriveKey>) -> Result<FetchedTlkShares, PushError> {
        let response: CuttlefishFetchRecoverableTlkSharesResponse = self.invoke_cuttlefish("fetchRecoverableTLKShares", CuttlefishFetchRecoverableTlkSharesRequest {
            for_peer: Some(user.identifier.clone()),
        }).await?;

        let state = self.state.read().await;
        open_recoverable_views(&response.shares, &state.state, &user.encryption_key)
    }

    pub async fn get_share_tlks(&self) -> Result<Vec<CuttlefishSerializedKey>, PushError> {
        let state = self.state.read().await;
        let state_key = state.get_cloudkey_access_key()?;
        let mut results = vec![];
        for k in &state.keystore.0 {
            if k.keyclass != "tlk".to_string() { continue }
            results.push(k.serialize(&state_key));
        }
        Ok(results)
    }

    pub async fn store_keys(&self, keys: &[CuttlefishSerializedKey]) -> Result<(), PushError> {
        let mut state = self.state.write().await;
        let access_key = state.get_cloudkey_access_key()?;
        for key in keys {
            let key = CloudKey::from_serialized_key(key.clone(), &access_key);
            state.unverified_share_zones.remove(&key.zone_name);
            state.keystore.store_key(key);
        }
        (self.update_state)(&state);
        Ok(())
    }

    // Separate from store_keys because join_clique stores the escrow path's shares itself; its
    // caller notes the skipped ones once the join has gone through.
    async fn note_unverified_shares(&self, zones: &[String]) {
        if zones.is_empty() {
            return;
        }
        let mut state = self.state.write().await;
        state.note_unverified_shares(zones);
        (self.update_state)(&state);
    }

    pub fn generate_stable_info(&self, state: &KeychainClientState) -> PeerStableInfo {
        // maximum clock between all our peers
        let next_stable_clock = state.peers().filter_map(|d| d.get_stable_info().ok().map(|a| a.clock())).max().unwrap_or(0) + 1;
        PeerStableInfo {
            clock: Some(next_stable_clock),
            frozen_policy_version: Some(5),
            // these hashes are hardcoded
            frozen_policy_hash: Some("SHA256:O/ECQlWhvNlLmlDNh2+nal/yekUC87bXpV3k+6kznSo=".to_string()),
            secrets: vec![],
            // TODO maybe iOS?
            os_version: Some(format!("macOS {} ({})", self.config.get_debug_meta().user_version, self.config.get_register_meta().software_version)),
            device_name: Some("".to_string()), // TODO
            serial_number: Some(self.config.get_serial_number()),
            flexible_policy_version: Some(20),
            flexible_policy_hash: Some("SHA256:OIzjC3WyLGrM8GAd/EyIfVzTJdYmcGoKPFdQeWeRZTY=".to_string()),
            user_controllable_view_status: Some(1),
            is_inherited_account: Some(false),
            ..Default::default()
        }
    }

    pub async fn share_tlks_to_peer(&self, peer: &EncodedPeer, tlks: &[CuttlefishSerializedKey]) -> Result<(), PushError> {
        let mut state = self.state.write().await;
        let user_identity_ref = state.user_identity.as_ref().unwrap();

        let shares = user_identity_ref.share_tlks(tlks, peer.0.hash(), &peer.get_encryption_key()?)?;

        if let CuttlefishUpdateTrustResponse { changes: Some(changes) } = self.invoke_cuttlefish("updateTrust", CuttlefishUpdateTrustRequest {
            restore_point: state.state_token.clone(),
            peer_id: Some(user_identity_ref.identifier.clone()),
            tlkshares: shares,
            ..Default::default()
        }).await? {
            self.apply_changes(changes, &mut state);
        }

        Ok(())
    }

    pub async fn join_clique_from_escrow(&self, bottle: &EscrowData, password: &[u8], device_password: &[u8]) -> Result<(), PushError> {
        let other_identity = self.recover_bottle(bottle, password).await?;

        let new_identity = self.new_user_identity(false).await?;
        let state = self.state.read().await;
        let my_identity = state.user_identity.as_ref().unwrap();

        info!("Self vouching as {} {:?}", other_identity.identifier, state.state.keys().collect::<Vec<_>>());
        let voucher = other_identity.vouch_for(my_identity.identifier.clone())?;

        drop(state);

        let shares = self.fetch_shares_for(&other_identity).await?;
        if shares.keys.is_empty() {
            return Err(PushError::PeerNoShares)
        }
        info!("Joining with {} shared keys.", shares.keys.len());

        self.join_clique(device_password, &new_identity, Some(voucher), &shares.keys, vec![]).await?;
        self.note_unverified_shares(&shares.unverified_zones).await;
        Ok(())
    }

    pub async fn join_clique(&self, device_password: &[u8], private_identity: &PrivateUserIdentity, voucher: Option<SignedInfo>, with_tlk_shares: &[CuttlefishSerializedKey], viewkeys: Vec<ViewKeys>) -> Result<(), PushError> {
        if let Some(voucher) = &voucher {
            self.derive_trust_from_included_peer(Voucher::decode(Cursor::new(voucher.info()))?.sponsor.as_ref().unwrap()).await?;
        } else {
            self.reset_trust().await;
        }

        let state = self.state.read().await;

        info!("Joining clique");

        let user_identity_ref = state.user_identity.as_ref().unwrap();

        let mut new_state = user_identity_ref.current_state.clone();
        if !new_state.includeds.contains(&user_identity_ref.identifier) {
            // let myself in the door
            new_state.includeds.push(user_identity_ref.identifier.clone());
        }
        *new_state.clock.as_mut().unwrap() += 1;

        let using_voucher = voucher.is_some();
        let peer = CuttlefishPeer {
            hash: Some(user_identity_ref.identifier.clone()),
            permanent_info: Some(user_identity_ref.info.clone()),
            stable_info: Some(user_identity_ref.sign_payload(self.generate_stable_info(&state), "TPPB.PeerStableInfo")?),
            dynamic_info: Some(user_identity_ref.sign_payload(new_state.clone(), "TPPB.PeerDynamicInfo")?),
            voucher,
        };

        drop(state);

        let my_bottle = self.create_bottle(device_password, private_identity).await?;

        let mut state = self.state.write().await;
        let user_identity_ref = state.user_identity.as_ref().unwrap();

        let shares = user_identity_ref.share_tlks(with_tlk_shares, peer.hash(), &EcKey::public_key_from_der(&user_identity_ref.encryption_key.get_public_key()?)?)?;
        if using_voucher {
            if let CuttlefishJoinWithVoucherResponse { changes: Some(changes) } = self.invoke_cuttlefish("joinWithVoucher", CuttlefishJoinWithVoucherRequest {
                restore_point: state.state_token.clone(),
                peer: Some(peer),
                bottle: Some(my_bottle),
                keys: viewkeys,
                shares
            }).await? {
                self.apply_changes(changes, &mut state);
            }
        } else {
            if let CuttlefishEstablishResponse { changes: Some(changes), records } = self.invoke_cuttlefish("establish", CuttlefishEstablshRequest {
                peer: Some(peer),
                bottle: Some(my_bottle),
                keys: viewkeys,
                shares,
            }).await? {
                self.apply_changes(changes, &mut state);
            }
        }
        
        state.user_identity.as_mut().unwrap().current_state = new_state;
        (self.update_state)(&state);

        if with_tlk_shares.is_empty() {
            let state = state.downgrade();
            // fetch tlk shares
            let shares = self.fetch_shares_for(state.user_identity.as_ref().unwrap()).await?;
            drop(state);
            self.store_keys(&shares.keys).await?;
            self.note_unverified_shares(&shares.unverified_zones).await;
        } else {
            drop(state);
            self.store_keys(with_tlk_shares).await?;
        }

        info!("Joined clique!");

        Ok(())
    }

    async fn create_bottle(&self, password: &[u8], private_identity: &PrivateUserIdentity) -> Result<Bottle, PushError> {
        let escrow_bottle = EscrowBottle::new();

        let mut state = self.state.write().await;

        let adsid = state.adsid.clone();
        
        let encryption = escrow_bottle.derive_encryption_key(&adsid)?;
        let signing = escrow_bottle.derive_signing_key(&adsid)?;

        let user_identity_ref = state.user_identity.as_ref().unwrap();

        let internal = OtInternalBottle {
            signing_key: Some(OtPrivateKey {
                key_type: Some(1),
                key_data: Some(ec_key_to_apple(&private_identity.signing)),
            }),
            encryption_key: Some(OtPrivateKey {
                key_type: Some(1),
                key_data: Some(ec_key_to_apple(&private_identity.encryption)),
            }),
        };
        
        let iv: [u8; 32] = rand::random();
        let cipher = AesGcm::<Aes256, U32>::new(&escrow_bottle.derive_key(&adsid).into());
        let result = cipher.encrypt(Nonce::from_slice(&iv), internal.encode_to_vec().as_ref()).map_err(|_| PushError::AESGCMError)?;

        let bottle_id = Uuid::new_v4().to_string().to_uppercase();

        let ot_bottle = OtBottle {
            peer_id: Some(user_identity_ref.identifier.clone()),
            bottle_id: Some(bottle_id.clone()),
            escrowed_encryption_key: Some(encryption.public_key_to_der()?),
            escrowed_signing_key: Some(signing.public_key_to_der()?),
            peer_encryption_key: Some(user_identity_ref.encryption_key.get_public_key()?),
            peer_signing_key: Some(user_identity_ref.signing_key.get_public_key()?),
            ciphertext: Some(OtAuthenticatedCiphertext {
                ciphertext: Some(result[..result.len() - 16].to_vec()),
                authentication_code: Some(result[result.len() - 16..].to_vec()),
                initialization_vector: Some(iv.to_vec()),
            })
        };

        let data = ot_bottle.encode_to_vec();

        let peer_signature = user_identity_ref.signing_key.sign(KeystoreDigest::Sha384, KeystorePadding::None, &data)?;

        let key = PKey::from_ec_key(signing.clone())?;
        let mut signer = Signer::new(MessageDigest::sha384(), &key)?;
        signer.update(&data)?;
        let escrow_signature = signer.sign_to_vec()?;
        let escrowed_signing_key = signing.public_key_to_der()?;

        let bottle = Bottle {
            bottle: Some(data),
            escrowed_signing_key: Some(escrowed_signing_key.clone()),
            escrowed_key_signature: Some(escrow_signature),
            peer_key_signature: Some(peer_signature),
            peer_id: Some(user_identity_ref.identifier.clone()),
            bottle_id: Some(bottle_id.clone()),
        };

        let bottle_label = format!("com.apple.icdp.record.{}", user_identity_ref.identifier.clone());

        state.current_bottle = Some(CurrentBottle {
            bottle_id: bottle_id.clone(), 
            escrowed_signing_key: escrowed_signing_key.clone(), 
            bottle: escrow_bottle.clone(),
        }.save(&state.dsid)?);

        drop(state);

        let mut anisette_lock = self.anisette.lock().await;
        let machine_id = anisette_lock.get_headers().await?.get("X-Apple-I-MD-M").unwrap().clone();
        drop(anisette_lock);

        if let Err(e) = self.enroll(password, &bottle_label, &machine_id, &escrow_bottle.timestamp, bottle_id.clone(), escrowed_signing_key.clone(), &plist_to_bin(&escrow_bottle)?).await {
            if let PushError::EscrowError(_) = &e {
                self.delete(&bottle_label).await?;
                self.enroll(password, &bottle_label, &machine_id, &escrow_bottle.timestamp, bottle_id, escrowed_signing_key, &plist_to_bin(&escrow_bottle)?).await?;
            } else {
                return Err(e)
            }
        }

        Ok(bottle)
    }

    pub async fn change_escrow_password(&self, new_password: &[u8]) -> Result<(), PushError> {
        let state = self.state.read().await;
        let Some(escrow_bottle) = state.current_bottle.clone() else { return Ok(()) };

        let escrow_bottle = CurrentBottle::restore(&escrow_bottle, &state.dsid)?;

        let user_identity_ref = state.user_identity.as_ref().unwrap();
        let bottle_label = format!("com.apple.icdp.record.{}", user_identity_ref.identifier.clone());
        
        drop(state);

        let mut anisette_lock = self.anisette.lock().await;
        let machine_id = anisette_lock.get_headers().await?.get("X-Apple-I-MD-M").unwrap().clone();
        drop(anisette_lock);

        self.delete(&bottle_label).await?;
        self.enroll(new_password, &bottle_label, &machine_id, &escrow_bottle.bottle.timestamp, 
                escrow_bottle.bottle_id.clone(), escrow_bottle.escrowed_signing_key.clone(), &plist_to_bin(&escrow_bottle.bottle)?).await?;
        Ok(())
    }

    async fn get_escrow_headers(&self) -> Result<HeaderMap, PushError> {
        let state_lock = self.state.read().await;
        let mut map = HeaderMap::new();
        map.insert("User-Agent", self.config.get_normal_ua("com.apple.sbd/638.100.48").parse().unwrap());
        map.insert("Accept-Language", "en-US,en;q=0.9".parse().unwrap());
        map.insert("x-apple-i-device-type", "1".parse().unwrap());
        map.insert("Accept", "*/*".parse().unwrap());
        map.insert("X-Apple-I-Locale", "en_US".parse().unwrap());        
        drop(state_lock);

        let base_headers = self.anisette.lock().await.get_headers().await?.clone();
        let service_info = self.config.get_adi_mme_info("com.apple.AuthKit/1 (com.apple.sbd/638.100.48)", !base_headers["X-Mme-Client-Info"].contains("iPhone OS"));
        let base_headers = escrow_anisette_headers(base_headers, service_info);

        map.extend(base_headers.into_iter().map(|(a, b)| (HeaderName::from_str(&a).unwrap(), b.parse().unwrap())));

        Ok(map)
    }

    async fn invoke_escrow<T: DeserializeOwned>(&self, request: EscrowRequest) -> Result<T, PushError> {
        let auth = self.token_provider.get_gsa_token("com.apple.gs.idms.pet").await.ok_or(PushError::TokenMissing)?;
        let email = self.token_provider.get_gsa_email().await.expect("no email!");

        let state = self.state.read().await;
        let headers = self.get_escrow_headers().await?;
        let identity = headers["X-Mme-Client-Info"].to_str().unwrap();
        let profile = if identity.contains("<Android;") { "android" }
            else if identity.contains("<macOS;") || identity.contains("<Mac OS X;") { "macos" }
            else if identity.contains("<iPhone OS;") { "ios" } else { "apple" };
        let resp = REQWEST.post(format!("{}/escrowproxy/api/{}", state.host, request.command.get_url()))
            .headers(headers)
            .header("Content-Type", "application/x-apple-plst")
            .basic_auth(&email, Some(&auth))
            .body(plist_to_string(&request)?)
            .send().await?; 

        if !resp.status().is_success() {
            warn!("stage=escrow_request command={} http={} host={} profile={} token_source=gsa_pet",
                request.command.get_url(), resp.status().as_u16(), resp.url().host_str().unwrap_or("unknown"), profile);
            let error: Value = plist::from_bytes(&resp.bytes().await?)?;
            warn!("stage=escrow_response ec={:?}", error.as_dictionary().and_then(|body| body.get("errorCode")).and_then(Value::as_signed_integer));
            return Err(PushError::EscrowError(error))
        }

        Ok(plist::from_bytes(&resp.bytes().await?)?)
    }

    pub async fn enroll(&self, password: &[u8], label: &str, mid: &str, formatted_time: &str, bottle_id: String, escrowed_signing_key: Vec<u8>, record: &[u8]) -> Result<(), PushError> {
        #[derive(Deserialize)]
        #[serde(rename_all = "camelCase")]
        struct ClubResponse {
            club_cert: String,
        }

        let acceptable_versions = vec![101u32, 500, 103, 102];

        let txnuid = Uuid::new_v4().to_string().to_uppercase();
        let ClubResponse { club_cert } = self.invoke_escrow(EscrowRequest {
            base_root_cert_versions: Some(acceptable_versions.clone()),
            command: EscrowCommand::Getclub,
            label: "com.apple.icdp.record".to_string(),
            transaction_uuid: txnuid.clone(),
            trusted_root_cert_versions: Some(acceptable_versions),
            user_action_label: "cdpd: type=SignIn; endpoint=HandleCloudDataProtectionState; backupActivity=CheckAndRemoveExistingThenEnableSecureBackupRecord".to_string(),
            version: 1,
            ..Default::default()
        }).await?;

        let state = self.state.read().await;

        let cert_bytes = base64_decode(&club_cert);
        let escrow_blob = create_escrow_blob(&state.dsid, password, record, label, &cert_bytes, &formatted_time)?;

        let mut numeric_length = None;
        if let Ok(str) = str::from_utf8(password) {
            if str.chars().all(|c| c.is_ascii_digit()) {
                numeric_length = Some(str.len() as u32)
            }
        }

        let metadata = EscrowMetadata {
            serial: self.config.get_serial_number(),
            build: self.config.get_register_meta().software_version,
            passcode_generation: 13,
            timestamp: formatted_time.to_string(),
            bottle_id,
            client_metadata: Value::Dictionary(Dictionary::from_iter([
                ("SecureBackupUsesNumericPassphrase", Value::Boolean(numeric_length.is_some())),
                ("SecureBackupUsesComplexPassphrase", Value::Integer(1.into())),
                ("device_name", Value::String(self.config.get_device_name())),
                ("SecureBackupMetadataTimestamp", Value::String(formatted_time.to_string())),
                ("device_platform", Value::Integer(2.into())), // 1 for iPhone
                ("device_model_class", Value::String("iMac".to_string())), // iPhone, other classes?
                ("device_mid", Value::String(mid.to_string())),
                ("device_model", Value::String(self.config.get_register_meta().hardware_version)),
                ("SecureBackupNumericPassphraseLength", Value::Integer(numeric_length.unwrap_or(0).into())),
                ("device_model_version", Value::String(self.config.get_register_meta().hardware_version)),
            ])),
            escrowed_spki: escrowed_signing_key.into(),
            multiple_icsc: true,
        };
        let dsid = state.dsid.clone();
        drop(state);

        self.invoke_escrow::<Value>(EscrowRequest {
            blob: Some(base64_encode(&escrow_blob)),
            blob_digest: Some(base64_encode(&sha1(&escrow_blob))),
            command: EscrowCommand::Enroll,
            dsid: Some(dsid),
            label: label.to_string(),
            metadata: Some(base64_encode(&plist_to_bin(&metadata)?)),
            transaction_uuid: txnuid.clone(),
            user_action_label: "cdpd: type=SignIn; endpoint=HandleCloudDataProtectionState; backupActivity=CheckAndRemoveExistingThenEnableSecureBackupRecord".to_string(),
            version: 1,
            ..Default::default()
        }).await?;


        Ok(())
    }

    pub async fn delete(&self, label: &str) -> Result<(), PushError> {
        let txnuid = Uuid::new_v4().to_string().to_uppercase();
        self.invoke_escrow::<Value>(EscrowRequest {
            command: EscrowCommand::Delete,
            label: format!("{}.double", label),
            transaction_uuid: txnuid.clone(),
            user_action_label: "cdpd: type=UpdatePasscode; endpoint=Unknown; backupActivity=CheckAndRemoveExistingThenEnableSecureBackupRecord".to_string(),
            version: 1,
            ..Default::default()
        }).await?;

        self.invoke_escrow::<Value>(EscrowRequest {
            command: EscrowCommand::Delete,
            label: label.to_string(),
            transaction_uuid: txnuid.clone(),
            user_action_label: "cdpd: type=UpdatePasscode; endpoint=Unknown; backupActivity=CheckAndRemoveExistingThenEnableSecureBackupRecord".to_string(),
            version: 1,
            ..Default::default()
        }).await?;
        Ok(())
    }

    pub async fn try_recover_escrow(&self, label: &str, password: &[u8]) -> Result<Vec<u8>, PushError> {
        #[derive(Deserialize)]
        #[serde(rename_all = "camelCase")]
        struct EscrowRecoverResponse {
            resp_blob: String,
            dsid: String,
            #[serde(rename = "clubTypeID")]
            club_type_id: Option<u32>,
        }

        let srp_client = SrpClient::<Sha256>::new(&G_2048);

        let a: Vec<u8> = (0..32).map(|_| rand::random::<u8>()).collect();
        let a_pub = srp_client.compute_public_ephemeral(&a);

        let txnuid = Uuid::new_v4().to_string().to_uppercase();
        let EscrowRecoverResponse { resp_blob, dsid, club_type_id } = self.invoke_escrow(EscrowRequest {
            blob: Some(base64_encode(&a_pub)),
            command: EscrowCommand::SrpInit,
            label: label.to_string(),
            transaction_uuid: txnuid.clone(),
            user_action_label: "com.apple.sbd: escrow recovery".to_string(),
            version: 1,
            ..Default::default()
        }).await?;

        let (header, sections) = msg_from_bin(&base64_decode(&resp_blob), 24, 3);
        
        let verifier: SrpClientVerifier<Sha256> = srp_client
            .process_reply(&a, &dsid.as_bytes(), &password, &sections[1], &sections[2], false)
            .unwrap();
        
        let m = verifier.proof();
        
        #[derive(DekuRead, DekuWrite)]
        #[deku(endian = "big")]
        struct SrpInitHeader {
            unk1: u32,
            ver: u32,
            req_id: [u8; 16],
        }

        let (_, mut decoded) = SrpInitHeader::from_bytes((&header, 0))?;

        // change these for the response, the format is the same
        decoded.unk1 = 165;
        decoded.ver = if club_type_id == Some(1) { 2 } else { 0 };

        let mut payload = KeyVaultMessage::new(decoded.to_bytes()?);
        payload.section_sized(&sections[0], 20); // id
        payload.section(m);

        #[derive(Deserialize)]
        #[serde(rename_all = "camelCase")]
        struct RecoverResponse {
            resp_blob: String,
        }

        let RecoverResponse { resp_blob } = self.invoke_escrow(EscrowRequest {
            blob: Some(base64_encode(&payload.into_payload())),
            command: EscrowCommand::Recover,
            label: label.to_string(),
            transaction_uuid: txnuid.clone(),
            user_action_label: "com.apple.sbd: escrow recovery".to_string(),
            version: 1,
            ..Default::default()
        }).await?;

        let (h, payloads) = msg_from_bin(&base64_decode(&resp_blob), if club_type_id == Some(1) { 40 } else { 24 }, 3);

        verifier.verify_server(&payloads[0]).unwrap();

        let version = u32::from_be_bytes(h[4..8].try_into().unwrap());

        // there are three known versions: 2, 1, and 0.
        // pray i never have to see version 1
        let result = match version {
            0 => decrypt(Cipher::aes_256_cbc(), &verifier.key(), Some(&payloads[1]), &payloads[2])?,
            2 => {
                let key: [u8; 32] = verifier.key().try_into().unwrap();

                let cipher = AesGcm::<Aes256, U16>::new(&key.into());
                cipher.decrypt(Nonce::from_slice(&payloads[1]), &*payloads[2]).map_err(|_| PushError::AESGCMError)?
            },
            _version => {
                warn!("Unknown version payloads {}", payloads.iter().map(|a| encode_hex(&a)).collect::<Vec<_>>().join(" "));
                return Err(PushError::UnimplementedEscrow(_version))
            },
        };

        // this is the same blob as the inner escrow blob
        let (headers, payloads) = msg_from_bin(&result, 16, 6);
        
        let (_, header) = InnerMessageHeader::from_bytes((&headers, 0))?;

        let mut derived_key = [0u8; 16];
        pbkdf2_hmac(password, &payloads[1], header.rounds as usize, MessageDigest::sha256(), &mut derived_key)?;

        let dec = decrypt(Cipher::aes_128_cbc(), &derived_key, Some(&payloads[1][..16]), &payloads[3])?;

        Ok(dec)
    }
}

#[cfg(test)]
mod tlkshare_signing_tests {
    use super::*;
    use cloudkit_proto::record::field::{Identifier as FieldIdentifier, Value as CkValue};

    // The expected payloads below are built by hand from -[CKKSTLKShare dataForSigning:]
    // (apple-oss-distributions/Security, keychain/ckks/CKKSTLKShare.m), not from our code.

    const WRAPPED_TLK: &[u8] = b"wrapped-tlk";

    fn field(name: &str, value: CkValue) -> Field {
        Field { identifier: Some(FieldIdentifier { name: Some(name.to_string()) }), value: Some(value) }
    }

    fn string(s: &str) -> CkValue {
        CkValue { string_value: Some(s.to_string()), ..Default::default() }
    }

    fn bytes(b: &[u8]) -> CkValue {
        CkValue { bytes_value: Some(b.to_vec()), ..Default::default() }
    }

    fn int(i: i64) -> CkValue {
        CkValue { signed_value: Some(i), ..Default::default() }
    }

    fn double(d: f64) -> CkValue {
        CkValue { double_value: Some(d), ..Default::default() }
    }

    fn date(secs_since_2001: f64) -> CkValue {
        CkValue { date_value: Some(cloudkit_proto::Date { time: Some(secs_since_2001) }), ..Default::default() }
    }

    fn reference() -> CkValue {
        CkValue { reference_value: Some(Reference::default()), ..Default::default() }
    }

    /// Every field CKKS itself writes on a tlkshare record.
    fn share_record(extras: Vec<Field>) -> Vec<Field> {
        let mut fields = vec![
            field("version", int(1)),
            field("receiver", string("receiver-peer")),
            field("sender", string("sender-peer")),
            field("wrappedkey", string(&base64_encode(WRAPPED_TLK))),
            field("curve", int(4)),
            field("epoch", int(1)),
            field("poisoned", int(0)),
            field("receiverPublicEncryptionKey", string(&base64_encode(b"receiver-key"))),
            field("signature", string(&base64_encode(b"signature"))),
            field("parentkeyref", reference()),
        ];
        fields.extend(extras);
        fields
    }

    fn apple_positional_payload() -> Vec<u8> {
        [
            &1u64.to_le_bytes()[..],
            b"receiver-peer",
            b"sender-peer",
            WRAPPED_TLK,
            &4u64.to_le_bytes()[..],
            &1u64.to_le_bytes()[..],
            &0u64.to_le_bytes()[..],
        ].concat()
    }

    fn apple_payload_with(extra: &[u8]) -> Vec<u8> {
        [apple_positional_payload(), extra.to_vec()].concat()
    }

    fn signing_payload(fields: &[Field]) -> Vec<u8> {
        CuttlefishTlkShare::from_record(fields).data_for_signing(fields)
    }

    #[test]
    fn share_signed_over_an_extra_field_verifies() {
        // A share whose record carries one field this code has never heard of, signed the way
        // an Apple device signs it. Before the extras were signed, every such share failed
        // verification and aborted the whole keychain join.
        let key = PKey::from_ec_key(EcKey::generate(&EcGroup::from_curve_name(Nid::SECP384R1).unwrap()).unwrap()).unwrap();
        let fields = share_record(vec![field("someFutureField", bytes(b"proof"))]);

        let mut signer = Signer::new(MessageDigest::sha256(), &key).unwrap();
        signer.update(&apple_payload_with(b"proof")).unwrap();
        let signature = signer.sign_to_vec().unwrap();

        let mut verifier = Verifier::new(MessageDigest::sha256(), &key).unwrap();
        verifier.update(&signing_payload(&fields)).unwrap();
        assert!(verifier.verify(&signature).unwrap());
    }

    #[test]
    fn record_without_extras_signs_only_the_positional_fields() {
        // Accounts that already join today have no extras; the known keys, including the
        // signature itself and the parent key reference, must stay out of the payload.
        assert_eq!(signing_payload(&share_record(vec![])), apple_positional_payload());
    }

    #[test]
    fn extras_are_signed_in_key_order_and_server_fields_are_not() {
        let fields = share_record(vec![
            field("zeta", string("Z")),
            field("server_modified", string("S")),
            field("alpha", string("A")),
        ]);
        assert_eq!(signing_payload(&fields), apple_payload_with(b"AZ"));
    }

    #[test]
    fn a_date_extra_is_signed_as_iso8601_counted_from_2001() {
        // CloudKit dates count seconds from 2001-01-01, and NSISO8601DateFormatter prints whole
        // seconds in UTC. Reading the value as Unix time would sign "1970-01-01T00:00:00Z".
        assert_eq!(signing_payload(&share_record(vec![field("created", date(0.0))])), apple_payload_with(b"2001-01-01T00:00:00Z"));
        assert_eq!(signing_payload(&share_record(vec![field("created", date(1.75))])), apple_payload_with(b"2001-01-01T00:00:01Z"));
    }

    #[test]
    fn a_date_extra_rounds_to_the_millisecond_before_dropping_the_fraction() {
        // CFDateFormatter rounds to the nearest millisecond before it prints whole seconds.
        // Expected strings measured with NSISO8601DateFormatter on macOS.
        let signed = |t: f64| signing_payload(&share_record(vec![field("created", date(t))]));
        assert_eq!(signed(1.9994), apple_payload_with(b"2001-01-01T00:00:01Z"));
        assert_eq!(signed(1.9995), apple_payload_with(b"2001-01-01T00:00:02Z"));
        assert_eq!(signed(-0.0001), apple_payload_with(b"2001-01-01T00:00:00Z"));
        assert_eq!(signed(-0.5), apple_payload_with(b"2000-12-31T23:59:59Z"));
    }

    #[test]
    fn numeric_extras_are_signed_as_eight_little_endian_bytes() {
        // NSNumber goes in via unsignedLongLongValue: two's complement for a negative
        // integer, truncation towards zero for a small positive double.
        assert_eq!(signing_payload(&share_record(vec![field("n", int(7))])), apple_payload_with(&7u64.to_le_bytes()));
        assert_eq!(signing_payload(&share_record(vec![field("n", int(-1))])), apple_payload_with(&[0xff; 8]));
        assert_eq!(signing_payload(&share_record(vec![field("n", double(2.9))])), apple_payload_with(&2u64.to_le_bytes()));
    }

    #[test]
    fn double_extras_match_nsnumber_unsigned_long_long() {
        // [[NSNumber numberWithDouble:d] unsignedLongLongValue], measured on an arm64 Mac. A whole
        // double below 2^55 reads back as two's complement; anything else keeps the low 64 bits
        // of a 128-bit conversion, so negative doubles do not all saturate.
        let signed = |d: f64| signing_payload(&share_record(vec![field("n", double(d))]));
        assert_eq!(signed(-2.0), apple_payload_with(&0xffff_ffff_ffff_fffeu64.to_le_bytes()));
        assert_eq!(signed(-1e5), apple_payload_with(&0xffff_ffff_fffe_7960u64.to_le_bytes()));
        assert_eq!(signed(-2.9), apple_payload_with(&[0xff; 8]));
        assert_eq!(signed(-1024.5), apple_payload_with(&0xffff_ffff_ffff_f800u64.to_le_bytes()));
        assert_eq!(signed(1e20), apple_payload_with(&0x6bc7_5e2d_6310_0000u64.to_le_bytes()));
        assert_eq!(signed(18446744073709551616.0), apple_payload_with(&0u64.to_le_bytes()));
        assert_eq!(signed(f64::INFINITY), apple_payload_with(&[0xff; 8]));
        assert_eq!(signed(f64::NEG_INFINITY), apple_payload_with(&0u64.to_le_bytes()));
    }

    #[test]
    fn extras_apple_does_not_sign_are_skipped() {
        let fields = share_record(vec![
            field("aReference", reference()),
            field("aList", CkValue { list_values: vec![string("item")], ..Default::default() }),
            field("anAsset", CkValue { asset_value: Some(cloudkit_proto::Asset::default()), ..Default::default() }),
        ]);
        assert_eq!(signing_payload(&fields), apple_positional_payload());
    }

    #[test]
    fn an_items_v2_aad_serializes_unknown_fields_like_a_tlk_share() {
        // -[CKKSItem makeAuthenticatedDataDictionaryUpdatingCKKSItemEncVer2:] uses the same rules as
        // dataForSigning. Reading the date as Unix time or saturating the double would fail decryption.
        let item = CuttlefishEncItem {
            r#gen: 3,
            encver: 2,
            parentkeyref: Reference {
                record_identifier: Some(cloudkit_proto::RecordIdentifier {
                    value: Some(cloudkit_proto::Identifier { name: Some("parent-key".to_string()), ..Default::default() }),
                    ..Default::default()
                }),
                ..Default::default()
            },
            ..Default::default()
        };
        let fields = vec![
            field("gen", int(3)),
            field("encver", int(2)),
            field("uploadver", string("iphone")),
            field("parentkeyref", reference()),
            field("server_modified", string("S")),
            field("aReference", reference()),
            field("created", date(0.0)),
            field("n", double(-2.0)),
        ];
        let expected = BTreeMap::from_iter([
            ("UUID", b"item-uuid".to_vec()),
            ("encver", 2u64.to_le_bytes().to_vec()),
            ("gen", 3u64.to_le_bytes().to_vec()),
            ("wrappedkey", b"parent-key".to_vec()),
            ("created", b"2001-01-01T00:00:00Z".to_vec()),
            ("n", 0xffff_ffff_ffff_fffeu64.to_le_bytes().to_vec()),
        ].map(|(k, v)| (k.to_string(), v)));
        assert_eq!(item.authenticated_data_v2("item-uuid", &fields), expected);
    }
}

#[cfg(test)]
mod recoverable_view_tests {
    use super::*;
    use cloudkit_proto::{CuttlefishRecord, CuttlefishRecoverableViewKeys, RecordIdentifier, record::field::{Identifier as FieldIdentifier, Value as CkValue}};

    // Apple lists every share of a zone (`view.tlkShares` in TrustedPeersHelper's Container.swift).
    // Read as a single message, protobuf merges them: the record then holds each known field twice,
    // and the signature is checked against a mix of two shares. These tests go through the wire
    // bytes because that merge happens in the decoder.

    struct Peer {
        identity: KeychainUserIdentity<SoftEcKey>,
        encoded: EncodedPeer,
    }

    fn p384() -> EcKey<Private> {
        EcKey::generate(&EcGroup::from_curve_name(Nid::SECP384R1).unwrap()).unwrap()
    }

    fn sign(key: &EcKey<Private>, digest: MessageDigest, data: &[u8]) -> Vec<u8> {
        let key = PKey::from_ec_key(key.clone()).unwrap();
        let mut signer = Signer::new(digest, &key).unwrap();
        signer.update(data).unwrap();
        signer.sign_to_vec().unwrap()
    }

    fn peer() -> Peer {
        let (signing, encryption) = (p384(), p384());
        let info = PeerPermanentInfo {
            signing_key: Some(signing.public_key_to_der().unwrap()),
            encryption_key: Some(encryption.public_key_to_der().unwrap()),
            ..Default::default()
        }.encode_to_vec();
        let signature = sign(&signing, MessageDigest::sha384(), &[b"TPPB.PeerPermanentInfo", &info[..]].concat());
        let identifier = format!("SHA256:{}", base64_encode(&sha256(&[&info[..], &signature[..]].concat())));
        let info = SignedInfo { info: Some(info), signature: Some(signature) };
        Peer {
            encoded: EncodedPeer(CuttlefishPeer { hash: Some(identifier.clone()), permanent_info: Some(info.clone()), ..Default::default() }),
            identity: KeychainUserIdentity {
                identifier,
                info,
                signing_key: SoftEcKey(signing),
                encryption_key: SoftEcKey(encryption),
                current_state: Default::default(),
            },
        }
    }

    fn known(peers: &[&Peer]) -> HashMap<String, EncodedPeer> {
        peers.iter().map(|p| (p.identity.identifier.clone(), p.encoded.clone())).collect()
    }

    fn tlk(uuid: &str, byte: u8) -> CuttlefishSerializedKey {
        CuttlefishSerializedKey {
            uuid: Some(uuid.to_string()),
            zone_name: Some("FindMy".to_string()),
            keyclass: Some("tlk".to_string()),
            key: Some(vec![byte; 64]),
        }
    }

    fn field(name: &str, value: CkValue) -> Field {
        Field { identifier: Some(FieldIdentifier { name: Some(name.to_string()) }), value: Some(value) }
    }

    fn string(s: &str) -> CkValue {
        CkValue { string_value: Some(s.to_string()), ..Default::default() }
    }

    fn int(i: i64) -> CkValue {
        CkValue { signed_value: Some(i), ..Default::default() }
    }

    fn record(name: &str, record_field: Vec<Field>) -> CuttlefishRecord {
        CuttlefishRecord {
            inner: Some(Record {
                record_identifier: Some(RecordIdentifier {
                    value: Some(Identifier { name: Some(name.to_string()), ..Default::default() }),
                    ..Default::default()
                }),
                record_field,
                ..Default::default()
            }),
        }
    }

    /// `proof` is the extra field newer devices add, signed after the known ones.
    fn share(from: &Peer, to: &Peer, tlk: &CuttlefishSerializedKey, proof: Option<&[u8]>) -> CuttlefishRecord {
        let to_key = to.encoded.get_encryption_key().unwrap();
        let ciphertext = IESCiphertext::new(&to_key, &tlk.encode_to_vec()).unwrap();
        let raw: HashMap<String, Value> = plist::from_value(&plist::to_value(&ciphertext).unwrap()).unwrap();
        let wrapped = plist_to_bin(&KeyedArchive::archive(raw).unwrap()).unwrap();

        // Built by hand from -[CKKSTLKShare dataForSigning:], not with our data_for_signing.
        let signed = [
            &1u64.to_le_bytes()[..],
            to.identity.identifier.as_bytes(),
            from.identity.identifier.as_bytes(),
            &wrapped,
            &4u64.to_le_bytes()[..],
            &1u64.to_le_bytes()[..],
            &0u64.to_le_bytes()[..],
            proof.unwrap_or_default(),
        ].concat();
        let mut fields = vec![
            field("version", int(1)),
            field("receiver", string(&to.identity.identifier)),
            field("sender", string(&from.identity.identifier)),
            field("wrappedkey", string(&base64_encode(&wrapped))),
            field("curve", int(4)),
            field("epoch", int(1)),
            field("poisoned", int(0)),
            field("signature", string(&base64_encode(&sign(&from.identity.signing_key.0, MessageDigest::sha256(), &signed)))),
        ];
        if let Some(proof) = proof {
            fields.push(field("tlkOwnershipProof", CkValue { bytes_value: Some(proof.to_vec()), ..Default::default() }));
        }
        record("share", fields)
    }

    fn tampered(mut share: CuttlefishRecord) -> CuttlefishRecord {
        for f in &mut share.inner.as_mut().unwrap().record_field {
            if f.identifier.as_ref().unwrap().name() == "epoch" {
                f.value = Some(int(2));
            }
        }
        share
    }

    fn class_key(class: &str, wrapped_by: &CuttlefishSerializedKey, raw: &[u8]) -> CuttlefishRecord {
        record(class, vec![
            field("class", string(class)),
            field("wrappedkey", string(&base64_encode(&SivKey(wrapped_by.key().to_vec()).encrypt(raw)))),
        ])
    }

    /// Decodes a zone the way it arrives, with one field 3 per share.
    fn view(current: &CuttlefishSerializedKey, shares: &[CuttlefishRecord]) -> CuttlefishRecoverableTlkShare {
        let mut wire = CuttlefishRecoverableTlkShare {
            service: Some("FindMy".to_string()),
            viewkeys: Some(CuttlefishRecoverableViewKeys {
                tlk: None,
                class_a: Some(class_key("classA", current, &[0xA; 64])),
                class_b: Some(class_key("classC", current, &[0xC; 64])),
            }),
            ..Default::default()
        }.encode_to_vec();
        for share in shares {
            prost::encoding::message::encode(3, share, &mut wire);
        }
        CuttlefishRecoverableTlkShare::decode(&wire[..]).unwrap()
    }

    fn open(view: &CuttlefishRecoverableTlkShare, peers: &[&Peer], me: &Peer) -> OpenedView {
        open_recoverable_view(view, &known(peers), &me.identity.encryption_key)
    }

    fn classes(opened: &OpenedView) -> Vec<(&str, &str)> {
        opened.keys.iter().map(|k| (k.keyclass(), k.uuid())).collect()
    }

    const ALL_KEYS: [(&str, &str); 3] = [("classA", "classA"), ("classC", "classC"), ("tlk", "tlk-1")];

    #[test]
    fn two_peers_sharing_one_zone_are_checked_separately() {
        // The shape every failing account logged: one share with tlkOwnershipProof, one without.
        // Both are valid, so the zone opens, and the TLK they both carry is kept once.
        let (me, mac, phone) = (peer(), peer(), peer());
        let tlk = tlk("tlk-1", 1);
        let view = view(&tlk, &[share(&mac, &me, &tlk, Some(b"proof")), share(&phone, &me, &tlk, None)]);

        let opened = open(&view, &[&mac, &phone], &me);
        assert!(opened.signature_failure.is_none());
        assert_eq!(classes(&opened), ALL_KEYS);
    }

    #[test]
    fn one_good_share_opens_the_zone_whatever_the_other_is() {
        // Whichever comes first: a share from a peer that left the circle, or with a bad
        // signature, is no reason to lose the zone.
        let (me, mac, gone) = (peer(), peer(), peer());
        let tlk = tlk("tlk-1", 1);
        let good = share(&mac, &me, &tlk, None);
        for bad in [share(&gone, &me, &tlk, None), tampered(share(&mac, &me, &tlk, None))] {
            for shares in [[good.clone(), bad.clone()], [bad.clone(), good.clone()]] {
                assert_eq!(classes(&open(&view(&tlk, &shares), &[&mac], &me)), ALL_KEYS);
            }
        }
    }

    #[test]
    fn a_zone_with_only_bad_signatures_gives_no_key_and_says_why() {
        let (me, mac) = (peer(), peer());
        let tlk = tlk("tlk-1", 1);
        let bad = tampered(share(&mac, &me, &tlk, None));
        let opened = open(&view(&tlk, &[bad.clone(), bad]), &[&mac], &me);
        assert!(opened.keys.is_empty());
        assert!(matches!(opened.signature_failure, Some(PushError::BadMsg)));
    }

    #[test]
    fn a_zone_with_only_a_replaced_tlk_gives_no_key() {
        // The old TLK opens none of the class keys. Storing it would mark the zone as done, so the
        // current TLK's share would never be asked for again.
        let (me, mac, phone) = (peer(), peer(), peer());
        let (old, current) = (tlk("tlk-0", 0), tlk("tlk-1", 1));
        let zone = view(&current, &[share(&mac, &me, &old, None), tampered(share(&phone, &me, &current, None))]);
        let (known, key) = (known(&[&mac, &phone]), &me.identity.encryption_key);

        assert!(open_recoverable_view(&zone, &known, key).keys.is_empty());
        // Next to a usable zone it is reported as unverified, not silently counted as opened.
        let mut good = view(&current, &[share(&mac, &me, &current, None)]);
        good.service = Some("Manatee".to_string());
        assert_eq!(open_recoverable_views(&[zone, good], &known, key).unwrap().unverified_zones, ["FindMy"]);
    }

    #[test]
    fn class_keys_shared_by_our_own_joins_do_not_replace_the_current_ones() {
        // join_clique shares every key it holds, class keys included. After the zone rolls, those
        // are out of date, and the key store keeps the last key it is given per class.
        let (me, mac) = (peer(), peer());
        let current = tlk("tlk-1", 1);
        let old_class_a = CuttlefishSerializedKey { keyclass: Some("classA".to_string()), ..tlk("classA-old", 9) };
        let view = view(&current, &[share(&mac, &me, &current, None), share(&me, &me, &old_class_a, None)]);
        assert_eq!(classes(&open(&view, &[&mac, &me], &me)), ALL_KEYS);
    }

    #[test]
    fn a_zone_that_cannot_be_opened_does_not_cost_the_other_zones() {
        // Signed correctly, but wrapped for somebody else's key, so it verifies and doesn't decrypt.
        let (me, mac, other) = (peer(), peer(), peer());
        let tlk = tlk("tlk-1", 1);
        let unopenable = view(&tlk, &[share(&mac, &other, &tlk, None)]);
        let mut good = view(&tlk, &[share(&mac, &me, &tlk, None)]);
        good.service = Some("Manatee".to_string());
        let (known, key) = (known(&[&mac]), &me.identity.encryption_key);

        let fetched = open_recoverable_views(&[unopenable.clone(), good], &known, key).unwrap();
        assert_eq!(fetched.keys.len(), ALL_KEYS.len());
        assert!(fetched.unverified_zones.is_empty());
        assert!(matches!(open_recoverable_views(&[unopenable], &known, key), Err(PushError::AESGCMError)));
    }

    #[test]
    fn a_share_of_a_replaced_tlk_does_not_stand_in_for_the_current_one() {
        // The class keys are wrapped with the current TLK only, and the key store keeps the last
        // TLK it is given for a zone.
        let (me, mac, phone) = (peer(), peer(), peer());
        let (old, current) = (tlk("tlk-0", 0), tlk("tlk-1", 1));
        let (from_mac, from_phone) = (share(&mac, &me, &old, None), share(&phone, &me, &current, None));
        for shares in [[from_mac.clone(), from_phone.clone()], [from_phone.clone(), from_mac.clone()]] {
            assert_eq!(
                classes(&open(&view(&current, &shares), &[&mac, &phone], &me)),
                [("classA", "classA"), ("classC", "classC"), ("tlk", "tlk-0"), ("tlk", "tlk-1")]
            );
        }
    }
}

#[cfg(test)]
mod escrow_identity_tests {
    use super::escrow_anisette_headers;
    use std::collections::HashMap;

    #[test]
    fn escrow_keeps_android_identity_with_android_generated_anisette() {
        let android = "<Pixel 7> <Android;14;UQ1A.240205.002> <com.apple.AuthKit/1 (com.apple.akd/1.0)>";
        let headers = HashMap::from([
            ("X-Mme-Client-Info".into(), android.into()),
            ("X-Apple-I-MD".into(), "test-otp".into()),
        ]);
        let result = escrow_anisette_headers(headers, "<iPhone15,2> <iPhone OS;17.4;21E219> <com.apple.sbd/638.100.48>".into());
        assert_eq!(result["X-Mme-Client-Info"], android);
        assert_eq!(result["X-Apple-I-MD"], "test-otp");
    }

    #[test]
    fn escrow_retains_service_profile_for_apple_anisette() {
        let headers = HashMap::from([("X-Mme-Client-Info".into(), "<iPhone15,2> <iPhone OS;17.4;21E219> <com.apple.akd/1.0>".into())]);
        let service = "<iPhone15,2> <iPhone OS;17.4;21E219> <com.apple.sbd/638.100.48>";
        let result = escrow_anisette_headers(headers, service.into());
        assert_eq!(result["X-Mme-Client-Info"], service);
    }

    #[test]
    fn escrow_keeps_native_mac_platform_when_service_config_is_iphone() {
        let native = "<Mac17,4> <macOS;26.5;25F71> <com.apple.AuthKit/1 (com.apple.akd/1.0)>";
        let headers = HashMap::from([("X-Mme-Client-Info".into(), native.into())]);
        let service = "<iPhone15,2> <iPhone OS;17.4;21E219> <com.apple.AuthKit/1 (com.apple.sbd/638.100.48)>";
        let result = escrow_anisette_headers(headers, service.into());
        assert_eq!(result["X-Mme-Client-Info"], "<Mac17,4> <macOS;26.5;25F71> <com.apple.AuthKit/1 (com.apple.sbd/638.100.48)>");
    }
}

#[cfg(test)]
mod class_key_tests {
    use super::*;

    fn state_holding(keys: &[(&str, &str)]) -> KeychainClientState {
        let mut state = KeychainClientState::new_with_host(
            "dsid".to_string(),
            "adsid".to_string(),
            "https://escrow.invalid".to_string(),
        );
        for (zone, class) in keys {
            state.keystore.store_key(CloudKey {
                uuid: format!("{zone}/{class}"),
                zone_name: zone.to_string(),
                keyclass: class.to_string(),
                key: EncryptedCloudKey(vec![]),
            });
        }
        state
    }

    fn missing_reason(state: &KeychainClientState, zone: &str) -> Option<ZoneKeyMissingReason> {
        match state.get_class_key(zone, "classC") {
            Err(PushError::ZoneKeyMissing { zone: z, reason }) if z == zone => Some(reason),
            _ => None,
        }
    }

    #[test]
    fn a_zone_whose_tlk_share_was_skipped_is_an_error_not_a_panic() {
        // One account's Manatee TLK share failed its signature check, so Manatee had no class
        // key. Saving the Find My service key into it hit expect("Insert class key not found")
        // and took the whole export task down.
        let mut state = state_holding(&[("FindMy", "classC")]);
        state.note_unverified_shares(&["Manatee".to_string()]);
        assert_eq!(missing_reason(&state, "Manatee"), Some(ZoneKeyMissingReason::ShareFailedSignature));
    }

    #[test]
    fn a_zone_never_shared_is_not_called_a_signature_fault() {
        // Callers tell the user a signature check failed only for ShareFailedSignature, so a zone
        // nobody sent a share for must not be reported that way. Other zones' keys must not stand
        // in for it either.
        let state = state_holding(&[("FindMy", "classC"), ("Manatee", "classA")]);
        assert_eq!(missing_reason(&state, "Manatee"), Some(ZoneKeyMissingReason::NoShare));
    }

    #[test]
    fn a_share_skipped_from_one_peer_but_verified_from_another_is_not_noted() {
        // Shares come from every peer; one good share gives the zone its keys, so a missing class
        // key there is not the skipped share's doing.
        let mut state = state_holding(&[("Manatee", "tlk")]);
        state.note_unverified_shares(&["Manatee".to_string()]);
        assert_eq!(missing_reason(&state, "Manatee"), Some(ZoneKeyMissingReason::NoShare));
    }

    #[test]
    fn a_zone_holding_its_class_key_can_be_saved_into() {
        let state = state_holding(&[("Manatee", "classA"), ("Manatee", "classC")]);
        assert_eq!(
            state.get_class_key("Manatee", "classC").unwrap().uuid,
            "Manatee/classC"
        );
    }
}
