# Verus-TLA

[![CI](https://github.com/anvil-verifier/verus-tla/actions/workflows/ci.yml/badge.svg)](https://github.com/anvil-verifier/verus-tla/actions/workflows/ci.yml)

A [Verus](https://github.com/verus-lang/verus) embedding of TLA (Temporal Logic of Actions), ported from [Anvil](https://github.com/anvil-verifier/anvil).

The crate provides:

- **`defs`** — `Execution`, `TempPred`, and the temporal connectives (`always`, `eventually`, `leads_to`, `weak_fairness`, `valid`, `entails`, `tla_forall`, `tla_exists`, `stable`, …).
- **`rules`** — verified TLA helper lemmas (modus ponens, weak-fairness, induction, monotonicity, ESR, etc.) for liveness and safety proofs.
- **`state_machine`** — `Action`, `StateMachine`, and `NetworkStateMachine` structs for defining state-transition systems with preconditions, transitions, and weak-fairness assumptions.

**Execution Model**

```rust
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}
```

## Usage

From crates.io:

```toml
[dependencies]
vstd = "=0.0.0-2026-11-29-0413"
verus_temporal_logic = "=0.1.0"
```

Each `vstd` version only works with the Verus release it ships with, so each release of this crate is verified against one Verus release and depends on exactly that `vstd` version. The [releases page](https://github.com/anvil-verifier/verus-tla/releases) lists the Verus release and `vstd` version for every version of this crate; use the one that matches your Verus.

To follow Verus `main` instead, use both crates from git and build Verus following [`BUILD.md`](https://github.com/verus-lang/verus/blob/main/BUILD.md). The `main` branch of this repository is verified against Verus `main` every night.

```toml
[dependencies]
vstd = { git = "https://github.com/verus-lang/verus.git" }
verus_temporal_logic = { git = "https://github.com/anvil-verifier/verus-tla" }
```

## Example

See [`examples/mutex.rs`](examples/mutex.rs), [`examples/resource_version.rs`](examples/resource_version.rs), [`examples/cas_loop.rs`](examples/cas_loop.rs), and [proofs](https://github.com/anvil-verifier/anvil/blob/main/src/controllers/vdeployment_controller/proof/liveness/rolling_update/composition.rs) in Anvil.

## Build & verify

This crate uses [`cargo verus`](https://github.com/verus-lang/verus).

```sh
# Verify the library (defs + rules + state_machine)
cargo verus verify --lib

# Verify one example
cargo verus verify --example [EXAMPLE]
# EXAMPLE := mutex | resource_version | cas_loop

# Verify all examples
cargo verus verify --examples
```

## License

MIT (inherited from the original [anvil temporal_logic module](https://github.com/anvil-verifier/anvil/tree/main/src/temporal_logic)).
