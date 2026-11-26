// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

#![forbid(unsafe_code)]
#![deny(warnings)]

use octonionica_native::{run_full_audit_json, run_fuzz};
use std::env;
use std::process;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: octonionica-native <audit|fuzz [N]>");
        process::exit(2);
    }
    match args[1].as_str() {
        "audit" => {
            println!("{}", run_full_audit_json());
        }
        "fuzz" => {
            let n: usize = args
                .get(2)
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(512);
            match run_fuzz(n) {
                Ok(done) => println!(
                    "{{\"status\":\"PASS\",\"fuzz_trials\":{},\"pillars\":6}}",
                    done
                ),
                Err(e) => {
                    eprintln!("FUZZ FAILURE: {}", e);
                    process::exit(1);
                }
            }
        }
        other => {
            eprintln!("Unknown subcommand '{}'. Use 'audit' or 'fuzz [N]'.", other);
            process::exit(2);
        }
    }
}
