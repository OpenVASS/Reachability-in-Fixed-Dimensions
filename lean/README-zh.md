# 偶数维 VASS 可达性的 Lean 证明

[English](README.md) · **简体中文**

本项目的前身是私有仓库 **Cloud-VASS**。本目录中的 Lean 源码和构建文件与[论文](../paper/reachability-in-even-dimension.pdf)第 38 节引用的 Cloud-VASS 提交 `71261dda4b6b439b5c81d03a8e9a555efe1dba7d` 一致。即使没有该私有仓库的访问权限，也可以在这里构建项目并验证证明。

本项目使用 [Lean 4.28.0](lean-toolchain) 和 [Mathlib v4.28.0](lakefile.toml)。[Lake 依赖清单](lake-manifest.json)记录了各项依赖的确切版本。

## 阅读证明

建议从[完备性命题](Statements/EvenComplete.lean)读起。[主定理](Proofs/Upper/EvenMachine/Theorem.lean) `VASS.Ordinary.even_complete` 将同一[二进制语言](Statements/EvenEncoding.lean)的[上界](Proofs/Upper/EvenMachine/Tape.lean)和[下界](Proofs/Upper/EvenHard/Theorem.lean)结合起来，证明了完备性。

[更强的命题](Statements/EvenSpecification.lean)及其[证明](Proofs/Upper/EvenMachine/Specification.lean)还给出了见证运行长度和判定时间的统一上界，并说明了归约输出的实例满足哪些限制。

## 构建与验证

安装 Lean 工具链管理器 `elan` 后，在本目录中运行以下命令。首次运行时会下载依赖。

```sh
lake exe cache get
lake build
```

构建完成后，可用以下命令查看定理及其依赖的公理。

```sh
lake env lean --stdin <<'LEAN'
import Proofs.Upper.EvenMachine.Specification
#print VASS.Ordinary.EvenComplete
#check VASS.Ordinary.even_complete
#print axioms VASS.Ordinary.even_complete
#print axioms VASS.Ordinary.even_specification
LEAN
```

下列命令使用全新的 Lean 内核重新检查证明。第一条检查主定理及其导入的模块，第二条检查整个项目。

```sh
lake env leanchecker --fresh -v Proofs.Upper.EvenMachine.Theorem
lake env leanchecker --fresh -v Proofs
```
