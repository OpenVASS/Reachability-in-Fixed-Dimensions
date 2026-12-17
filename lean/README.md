# Lean proofs of even-dimensional VASS reachability

**English** · [简体中文](README-zh.md)

**Cloud-VASS** was the private repository that preceded this project. The Lean sources and build files in this directory match its commit `71261dda4b6b439b5c81d03a8e9a555efe1dba7d`, cited in §38 of the [paper](../paper/reachability-in-even-dimension.pdf). You can build and check the proofs without access to Cloud-VASS.

The project pins [Lean 4.28.0](lean-toolchain) and [Mathlib v4.28.0](lakefile.toml). The [Lake manifest](lake-manifest.json) records the exact dependency revisions.

## Reading the proof

Start with the [statement of completeness](Statements/EvenComplete.lean). The [main theorem](Proofs/Upper/EvenMachine/Theorem.lean), `VASS.Ordinary.even_complete`, combines the [upper bound](Proofs/Upper/EvenMachine/Tape.lean) and [lower bound](Proofs/Upper/EvenHard/Theorem.lean) for the same [binary language](Statements/EvenEncoding.lean).

The [stronger specification](Statements/EvenSpecification.lean) and [its proof](Proofs/Upper/EvenMachine/Specification.lean) also cover the uniform bounds on witness length and decision time, and the restrictions on the output of the reduction.

## Building and checking

With the Lean toolchain manager `elan` installed, run the following commands from this directory. The first run downloads dependencies.

```sh
lake exe cache get
lake build
```

Inspect the theorem and its axiom dependencies after the build.

```sh
lake env lean --stdin <<'LEAN'
import Proofs.Upper.EvenMachine.Specification
#print VASS.Ordinary.EvenComplete
#check VASS.Ordinary.even_complete
#print axioms VASS.Ordinary.even_complete
#print axioms VASS.Ordinary.even_specification
LEAN
```

To replay the proofs in a fresh Lean kernel, run the first command for the main theorem and its imports, or the second for the whole project.

```sh
lake env leanchecker --fresh -v Proofs.Upper.EvenMachine.Theorem
lake env leanchecker --fresh -v Proofs
```
