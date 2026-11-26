#![allow(dead_code)]
use serde_json::Value;

pub const SPEC_VERSION: &str = "0.3.2";

pub fn load(name: &str) -> Vec<Value> {
	let path = format!("{}/vectors/{name}.json", env!("CARGO_MANIFEST_DIR"));
	let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	assert_eq!(v["spec_version"], SPEC_VERSION, "vectors of another specification version");
	v["vectors"].as_array().unwrap().clone()
}

/// Vectors of specification 0.4 copied under `vectors/<dir>` (`0.4.5`, `0.4.8`).
pub fn load04(dir: &str, name: &str) -> Vec<Value> {
	let path = format!("{}/vectors/{dir}/{name}.json", env!("CARGO_MANIFEST_DIR"));
	let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	assert!(v["spec_version"] == "0.4" || v["spec_version"] == "0.4.9" || v["spec_version"] == "0.5.0" || v["spec_version"] == "0.5.1", "vectors of another specification version");
	v["vectors"].as_array().unwrap().clone()
}
