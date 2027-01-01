# 书图 Ramsey 数的 Lean 4 证明

这里给出两组书图 Ramsey 数的精确值。每个证明都包含两部分。先构造一张少一个顶点的完全图，给出同时避开两本书的红蓝染色。再证明把顶点数增加到表中的精确值后，每种染色都至少出现一本指定颜色的书。

| 精确值 | 下界见证 | 红边最多页数 | 蓝边最多页数 | 单文件中的定理 |
| --- | --- | ---: | ---: | --- |
| $R(B_{63},B_{64})=255$ | [254 个顶点](outputs/进一步研究/15_书图端点/Red254.txt) | 62 | 63 | `KernelBooks.value_63_64` |
| $R(B_{70},B_{72})=285$ | [284 个顶点](outputs/进一步研究/15_书图端点/Red284.txt) | 69 | 71 | `KernelBooks.value_70_72` |

书图 $B_k$ 由共用一条边的 $k$ 个三角形组成。共同的边叫书脊，另外的 $k$ 个顶点互不相同。页顶点之间的边色没有限制。式子中的第一个参数对应红色，第二个参数对应蓝色。

[两题的中文证明](outputs/进一步研究/15_书图端点/README.md) · [单文件 Lean 源码](outputs/进一步研究/15_书图端点/SingleBooks.lean) · [核验记录](outputs/进一步研究/15_书图端点/verification.txt) · [两题精简包](outputs/进一步研究/BookEndpoints-Lean.zip)

## 复核这两题

只需 Lean 4.36.0。证明所需的全部数据都在 `SingleBooks.lean` 内，无需 Mathlib。从仓库根目录执行以下命令。若已解压精简包，直接进入其中的 `BookEndpoints` 目录，跳过第一行。

```console
cd outputs/进一步研究/15_书图端点
lean -j1 -DwarningAsError=true -o SingleBooks.olean SingleBooks.lean
```

编译成功后，两个定理的公理报告均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。可在同一目录用 Lean 自带的 `leanchecker` 重放证明。

**PowerShell**

```powershell
$env:LEAN_PATH = (Get-Location).Path
leanchecker -v SingleBooks
```

**Bash**

```bash
LEAN_PATH="$PWD" leanchecker -v SingleBooks
```

另可在同一目录执行 `python certBooks.py`，用 Python 标准库独立重建两张图，检查全部 72,317 条无向边的同色公共邻点数。这个检查只验证下界。上、下界的形式证明均在 Lean 源码中。

## 完整工程和研究资料

- [研究总览](outputs/进一步研究/README.md)汇集书图与完全二部图的结果、适用范围和参考资料。[交互总览](outputs/进一步研究/00_研究总览.html)可在克隆或下载仓库后用浏览器本地打开，点选矩阵可检查任意一条边上的书页数。
- [完整 Lean 工程](outputs/进一步研究/03_完整工程/README.md)用循环位移验证上述两张图。[相邻页数证明](outputs/进一步研究/03_完整工程/BookAdjacent64.lean)覆盖 $1\le n\le67$，[相差两页的证明](outputs/进一步研究/03_完整工程/BookGap72.lean)覆盖 $3\le n\le83$，其中 $n=6$ 时有例外。更大参数的结论见各定理的假设。
- [完整工程压缩包](outputs/进一步研究/BookFurther-Lean.zip)含 151 个工程模块、[核验记录](outputs/进一步研究/04_核验记录/verification.txt)和相关证书。依赖版本和从源码重建的命令见[工程说明](outputs/进一步研究/03_完整工程/README.md)。
- [早期中文报告](outputs/BookRamsey.pdf)与 [265 页对 267 页的证明](outputs/Book267.lean)保留了此前的成果。完整工程已收录基础模块。

文件中的 `SHA256SUMS` 或 `SHA256SUMS.txt` 用于核对文件完整性。请保留原始字节和换行符。
