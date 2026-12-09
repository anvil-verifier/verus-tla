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

Requires Verus release [0.2026.09.20](https://github.com/verus-lang/verus/releases/tag/release/0.2026.09.20.aef82ed) or later. Pin `vstd` to the version of your Verus release.

```toml
[dependencies]
vstd = "=0.0.0-2026-12-06-0432"
verus_temporal_logic = "0.1.2"
```

To follow Verus `main` instead, build Verus following [`BUILD.md`](https://github.com/verus-lang/verus/blob/main/BUILD.md) and use both crates from git:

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
