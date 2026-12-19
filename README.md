# zcash-encoding-lean

A formal verification of [`zcash_encoding`](https://github.com/zcash/librustzcash/tree/zcash_encoding-0.5.1/components/zcash_encoding), the Rust crate that reads and writes the encodings shared by Zcash's formats, is in progress.

The Lean states what the encodings must be for nodes to agree.

## Verifying the proofs

`lake build --wfail` checks every proof. [`elan`](https://github.com/leanprover/elan) installs the Lean version pinned in `lean-toolchain`.
