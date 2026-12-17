# Reachability in 2k-Dimensional Vector Addition Systems with States

**English** · [简体中文](README-zh.md)

**[Read the paper (PDF)](paper/reachability-in-even-dimension.pdf)**

The paper refers to **Cloud-VASS**, the private repository that preceded this project. The [Lean sources](lean/) here match the revision cited in §38.

How does the number of counters affect the complexity of reachability? A vector addition system with states (VASS) has a finite control graph and $`d`$ counters. Each transition adds an integer vector to the counters, which must stay nonnegative. Starting from a given configuration, can the system reach a specified control state with **exactly** the requested counter values?

## Main result

For every fixed even dimension $`d = 2k \ge 6`$, VASS reachability is **$`\mathbf{F}_k`$-complete** (Corollary 1.3). This holds both for general binary inputs and for unit updates between zero markings. In particular, reachability with six counters is TOWER-complete.

Here $`\mathbf{F}_k`$ denotes the complexity class at level $`k`$ of the fast-growing hierarchy and $`F_k`$ the corresponding function.

- **Lower bound (Theorem 1.1).** Reachability is $`\mathbf{F}_k`$-hard under $`\mathcal{F}_{k-1}`$ many-one reductions even when all counters start and end at zero and each step changes exactly one counter by $`+1`$ or $`-1`$.
- **Upper bound (Theorem 1.2).** For binary inputs of length $`s`$ with arbitrary initial and target counter values, a deterministic algorithm decides reachability in at most $`F_k(e(s))`$ steps. The same bound applies to the shortest run to a reachable target. A single elementary function $`e`$ works for all $`k \ge 3`$.
- **Formal verification (§38).** Both bounds have been verified in Lean 4 for the same binary language. The proofs cover the running times of the reduction and the decision procedure. The main completeness theorem is `VASS.Ordinary.even_complete`.

For odd dimensions $`d = 2k + 1 \ge 7`$, the general case still has a one-level gap. Reachability is $`\mathbf{F}_k`$-hard and belongs to $`\mathbf{F}_{k+1}`$ (§10.6).

## How to contribute

- Share [new AI-generated results](ai-results/), such as stronger bounds, shorter proofs or counterexamples.
- Use [Human interpretations](human-interpretations/) for informal discussion, worked examples and reading notes.
- To help write the [academic paper](collaborative-paper/), contribute draft sections or revisions there. Please state that you wish to collaborate and add your details to the [author list](collaborative-paper/AUTHORS.md).

## AI disclosure

OpenAI’s ChatGPT generated the full text of the current paper and all the [Lean proof code](lean/). It also ran the formal verification in Lean 4. **No human has checked the paper, the code or the verification results.**

The [contributors list](CONTRIBUTORS.md) credits the people who provided Codex agents for the initial paper and Lean proofs.

## Citation

The citation below covers only the AI-generated first draft of the paper and the Lean code. Please cite human interpretations separately.

> OpenVASS. (2026). *Reachability in 2k-Dimensional Vector Addition Systems with States* [AI-generated first draft and Lean code]. GitHub. <https://github.com/OpenVASS/Reachability-in-Fixed-Dimensions>

```bibtex
@misc{openvass2026reachability,
  author       = {{OpenVASS}},
  title        = {{Reachability in 2k-Dimensional Vector Addition Systems with States}},
  year         = {2026},
  howpublished = {GitHub repository},
  note         = {{AI}-generated first draft and {Lean} code},
  url          = {https://github.com/OpenVASS/Reachability-in-Fixed-Dimensions}
}
```

Machine-readable citation metadata is available in [CITATION.cff](CITATION.cff).

## License

© 2026 OpenVASS. This repository is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/deed.en). See [LICENSE](LICENSE) for the full terms.
