# Reachability in 2k-Dimensional Vector Addition Systems with States

[English](README.md) · **简体中文**

**[阅读论文（英文 PDF）](paper/reachability-in-even-dimension.pdf)**

本项目的前身是私有仓库 **Cloud-VASS**。本仓库收录的 [Lean 源码](lean/) 与论文第 38 节引用的版本一致。构建和验证步骤见 [Lean 中文说明](lean/README-zh.md)。

计数器的数量如何影响可达性问题的复杂度？带状态的向量加法系统（VASS）由一个有限控制图和 $`d`$ 个计数器组成。每次转移都给计数器向量加上一个整数向量，且所有计数器的值必须始终非负。从给定的初始配置出发，系统能否到达指定的控制状态，并使**每个计数器的值都恰好等于目标值**？

## 主要结果

对任意固定偶数维 $`d = 2k \ge 6`$，VASS 可达性问题是 **$`\mathbf{F}_k`$-完备的**（推论 1.3）。这一结论既适用于一般的二进制编码实例，也适用于只允许单位更新且起止计数器向量均为零的受限实例。特别地，六维 VASS 的可达性问题是 TOWER-完备的。

这里，$`\mathbf{F}_k`$ 表示快速增长层级中第 $`k`$ 级的复杂度类，$`F_k`$ 表示对应的函数。

- **下界（定理 1.1）**　即使所有计数器的初值和终值均为零，且每次转移只对一个计数器加一或减一，可达性问题在 $`\mathcal{F}_{k-1}`$ 多对一归约下仍是 $`\mathbf{F}_k`$-困难的。
- **上界（定理 1.2）**　设二进制编码的输入长度为 $`s`$，计数器的初值和目标值可以任意指定。确定性算法可在 $`F_k(e(s))`$ 步内判定可达性。若目标可达，最短运行的长度也不超过这一上界。同一个初等函数 $`e`$ 适用于所有 $`k \ge 3`$。
- **形式化验证（第 38 节）**　上下界均已在 Lean 4 中针对同一二进制语言完成形式化验证。验证范围包括归约和判定算法的运行时间。证明完备性的主定理为 `VASS.Ordinary.even_complete`。

对于奇数维 $`d = 2k + 1 \ge 7`$，一般情形下的上下界仍相差一级。可达性问题是 $`\mathbf{F}_k`$-困难的，且属于 $`\mathbf{F}_{k+1}`$（第 10.6 节）。

## 如何参与

- 欢迎在 [AI 后续成果目录](ai-results/README-zh.md) 分享初稿完成后由 AI 生成的新结果，例如更紧的上下界、更简洁的证明或反例。
- [人类解读目录](human-interpretations/README-zh.md)主要用于非正式交流，欢迎分享讲解、示例和阅读笔记。
- 如希望参与正式学术论文的撰写，请向[论文协作目录](collaborative-paper/README-zh.md)提交章节草稿或修改稿，明确表达合作意愿，并在[作者列表](collaborative-paper/AUTHORS.md)中填写个人信息。

## AI 说明

OpenAI 的 ChatGPT 独立撰写了当前版本的论文，生成了全部 [Lean 证明代码](lean/)，并使用 Lean 4 完成了形式化验证。**论文、代码及验证结果均未经人工核验。**

为初版论文和 Lean 证明提供 Codex 智能体的人员见[贡献者名单](CONTRIBUTORS.md)。

## 引用方式

以下引用仅适用于 AI 生成的论文初稿和 Lean 代码，不涵盖人类解读。如需引用人类解读，请单独引用相应文档。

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

机器可读的引用元数据见 [CITATION.cff](CITATION.cff)。

## 许可协议

© 2026 OpenVASS。本仓库内容采用[知识共享署名 4.0 国际许可协议（CC BY 4.0）](https://creativecommons.org/licenses/by/4.0/deed.zh-hans)，完整条款见 [LICENSE](LICENSE)。
