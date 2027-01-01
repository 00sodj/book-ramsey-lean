# 书图与完全二部图的 Ramsey 数 · 完整 Lean 工程

[BookFurther.lean](BookFurther.lean) 按顺序导入本轮所有证明，末尾列出本轮重点声明的类型和公理审计命令。基础工程 [BookRamsey.lean](BookRamsey.lean) 保留了上一轮完整源码及其审计，两个文件中都可以搜索定理名。

## 如何复查

使用 elan 提供的 Lean 4.36.0 和 Python 3.9 或更高版本。在此目录运行以下命令。

```console
lake exe cache get
python check.py --split
```

首次需要联网取得 Mathlib 及依赖。已在 `lake-manifest.json` 固定 Mathlib 到 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。保留锁文件，执行前请勿用 `lake update` 更新版本。依赖与编译缓存占用较大，建议使用较短的路径和充足的磁盘空间。

参数 `--split` 用于控制峰值内存。它核对基础文件的 SHA-256，在命名空间结束处分段，并在生成临时文件前确认原始分段拼接为原文。每段导入上一段。二部宿主的 146、134 两项保留原命题和全部输入，把两个较大的直接计算证明改用基础文件已经证明的 `Book.Double.by_orbits`，让 Lean 检查每个乘子保持输入不变、轨道完整覆盖所有位移以及代表元上的不等式。生成临时文件的代码见 `check.py` 中的 `faster_pairs` 和 `split_foundation`。省略 `--split` 即可直接编译原始整文件。

脚本用标准库检查 SHA-256，依次将 [order.txt](order.txt) 中的每个模块编译到新建的临时目录，使用 `-j1 -DwarningAsError=true`，再逐个运行 `leanchecker -v`。任何模块失败、声明缺失或发现指定集合之外的公理都会停止。允许的标准公理为 `propext`、`Classical.choice` 和 `Quot.sound`。脚本结束后自动清理临时编译文件。如要保存本次日志，使用 `python check.py --save ../my-logs`。

```console
python check.py --records
```

这个选项无需下载依赖。它只核对打包时附带的记录和文件哈希，不运行 Lean。请保留旁边的 `04_核验记录` 目录。SHA-256 用来发现意外改动。若要独立验证证明，应从源码重新执行完整命令。

## 源码入口

| 目标 | 建议先读 |
| --- | --- |
| 定义、一般上界和原有构造 | [BookRamsey](BookRamsey.lean) |
| 差两页书图 n = 72 及 3 到 83 的完整区间 | [BookGap72](BookGap72.lean) |
| 相邻书图 n = 64 及 1 到 67 的完整区间 | [BookAdjacent64](BookAdjacent64.lean) |
| 相邻页数 1 到 63 的区间 | [BookAdjacentInterval](BookAdjacentInterval.lean)、[BookRows58](BookRows58.lean) 与 [BookOffset](BookOffset.lean) |
| 64 与 65 页，88 与 89 页 | [BookTwistedLayers](BookTwistedLayers.lean) |
| 72 与 73 页，289 与 291 页 | [BookTernary](BookTernary.lean) |
| 80 与 81 页 | [BookAdjacent](BookAdjacent.lean) 与 [BookMarked](BookMarked.lean) |
| 150 与 151 页，601 与 603 页 | [BookKiyasu](BookKiyasu.lean) |
| 对称 Hadamard 矩阵 652 阶的存在性 | [BookSymmetric652](BookSymmetric652.lean) |
| 不同下标的普通 K₂,ₐ 与 K₂,ᵦ，含 163 和 164 | [BookOrdinaryPairs](BookOrdinaryPairs.lean) |
| 162 与 163 页，649 与 651 页 | [BookSixth](BookSixth.lean) |
| 相邻页数加倍，含 77 与 78 页、93 与 94 页、133 与 134 页 | [BookTileDouble](BookTileDouble.lean)、[BookCyclicDouble](BookCyclicDouble.lean)、[BookCyclic134](BookCyclic134.lean) 与 [BookDoubleKiyasu](BookDoubleKiyasu.lean) |
| 相邻页数 n ≡ 2 (mod 4)，至 198 全覆盖，至 414 覆盖 92 个 | [BookPaleyRange](BookPaleyRange.lean) 和 [BookEvenBeyond](BookEvenBeyond.lean) |
| 在会议图上保持原有蓝边并补一个点的限制 | [BookPreserveBlue](BookPreserveBlue.lean) |
| 会议图增加一顶点后改动旧边的下界 | [BookConferenceEdits](BookConferenceEdits.lean) 与 [BookConferenceCosts](BookConferenceCosts.lean) |
| 任意临界染色的度数范围、点对异色邻接数、保色置换移动点数 | [BookDegree](BookDegree.lean) 与 [BookDistance](BookDistance.lean) |
| 正则染色删四点的必要条件，含扩展到五点、六点的限制 | [BookTrim](BookTrim.lean) 与 [BookTrimMore](BookTrimMore.lean) |
| 逐行验证 310、374 和 534 个顶点 | [BookRows78](BookRows78.lean)、[BookRows94](BookRows94.lean) 与 [BookRows134](BookRows134.lean) |
| 进一步的有限域和平方构造 | [BookDoubleField](BookDoubleField.lean) 与 [BookKiyasuSquares](BookKiyasuSquares.lean) |
| 405 阶会议图和奇数范围 | [BookGraph405](BookGraph405.lean)、[BookQuartet](BookQuartet.lean) 与 [BookWalsh427](BookWalsh427.lean) |
| 差两页至 81 的早期区间，78 另见 BookGapRows78 | [BookSmallRanges](BookSmallRanges.lean) |
| 261 点，传递作用的最终矛盾 | [BookTransitive261](BookTransitive261.lean)，由 [BookQuasi](BookQuasi.lean) 与 [BookVariance](BookVariance.lean) 汇合 |
| 29 阶元素的射影作用和特征重数 | [BookShortOrbit](BookShortOrbit.lean)、[BookPrimeCounting](BookPrimeCounting.lean) 与 [BookPeriods](BookPeriods.lean) |
| 正则染色未饱和边的结构 | [BookSplitNorm](BookSplitNorm.lean) |
| 五层会议图及其推论 | [BookPlaneSigns](BookPlaneSigns.lean)、[BookPlaneOrder](BookPlaneOrder.lean) 与 [BookEightResults](BookEightResults.lean) |
| 普通完全二部图的对称性限制 | [BookAutomorphisms](BookAutomorphisms.lean) 与 [BookOrbitBounds](BookOrbitBounds.lean) |
| 会议图和会议矩阵删点后切换 | [BookCorner](BookCorner.lean)、[BookDeleted](BookDeleted.lean) |
| 均分两组的重复颜色下界 | [BookPolarity](BookPolarity.lean)、[BookCutTrace](BookCutTrace.lean) |
| 二部 298 的十一标签构造，区间至 301 和奇数至 603 | [BookBip298](BookBip298.lean) |
| 二部 238 和 4n−5 为素数幂的参数 | [BookBipBorder](BookBipBorder.lean) |
| 二部乘子构造的同余障碍 | [BookBipParity](BookBipParity.lean) |
| 二部 306 的四次特征与直接验证 | [BookQuarticPair](BookQuarticPair.lean)、[BookPacked306](BookPacked306.lean) |
| 普通 R(K₂,ₖ,K₂,ₖ₊₁) = 4k 的区间 1 至 106 和乘以 2ʳ 的推广 | [BookOrderRange](BookOrderRange.lean) |
| 由三个称重矩阵构造对称 Hadamard 矩阵，有限域与周期 Golay 对，404、596、1556 阶 | [BookPaired](BookPaired.lean)、[BookPairedField](BookPairedField.lean) 和 [BookPairedOrders](BookPairedOrders.lean) |
| 两个端点的判据、254 点相反两层的必要条件 | [BookOpposite](BookOpposite.lean) |
| 254 点和 284 点的素数幂阶保色置换群，固定点数与群阶限制 | [通用不等式](BookMotion.lean)、[254](BookMotion254.lean)、[284](BookMotion284.lean)、[群阶](BookMotionOrders.lean) 和 [最终列表](BookMotionSharp.lean) |
| 254 点平衡划分的特征多项式与更强的秩条件 | [BookBalanceTrace](BookBalanceTrace.lean) 和 [BookBalanceLimit](BookBalanceLimit.lean) |
| 254 点正则临界染色若存在平衡分组，跨组矩阵的秩有额外上界 | [BookBalanceWalk](BookBalanceWalk.lean) 与 [BookBalance](BookBalance.lean) |
| 对称矩阵倍增、两类 Paley 构造和普通相邻 K₂ 的推论 | [BookOrders](BookOrders.lean) 与 [BookOrderSeeds](BookOrderSeeds.lean) |
| 书图、普通与二部三种精确值均为 309，含无穷族 | [BookCommon](BookCommon.lean)、[BookGapGrid78](BookGapGrid78.lean) 和 [BookGapRows78](BookGapRows78.lean) |
| 不同大小分组的通用判据，普通与二部 490，二部 2 至 537 | [BookPacketBoard](BookPacketBoard.lean)、[BookBip490Data](BookBip490Data.lean) 和 [BookBip490](BookBip490.lean) |
| 斜会议矩阵倍增，二部 472 和区间 2 至 489 | [BookBip472](BookBip472.lean) |
| 两种尺寸的循环分组，二部 446、452 和区间 2 至 471 | [BookBipGrid](BookBipGrid.lean)、[BookBip446](BookBip446.lean) 与 [BookBip452](BookBip452.lean) |
| 十七倍无穷族，含二部 392 与区间至 445 | [BookBipSeventeen](BookBipSeventeen.lean) |
| 二部 386 的 55 组循环构造与 2 到 391 的全部精确值 | [BookBipLabel](BookBipLabel.lean) 和 [BookBip386](BookBip386.lean) |
| 十三倍无穷族，含二部 378 与区间至 385 | [BookBipQuartic](BookBipQuartic.lean) 和 [BookBipThirteen](BookBipThirteen.lean) |
| 二部 302 的两种尺寸分组构造，2 到 377 全覆盖 | [BookBip302Data](BookBip302Data.lean)、[BookBip302Gram](BookBip302Gram.lean) 和 [BookBip302](BookBip302.lean) |
| 二部证明中的中间区间及奇数至 5545 | [BookBipRange333](BookBipRange333.lean)、[BookBipRange335](BookBipRange335.lean)、[BookBipRange377](BookBipRange377.lean) 与 [BookOdd5545](BookOdd5545.lean) |
| 普通与二部同时取 4n−3，双层序列的反演限制 | [BookTripleLabels](BookTripleLabels.lean) |
| 两本书都有偶数页时的点对限制 | [BookIncidences](BookIncidences.lean) |
| 差两页的群作用限制，含所有 284 阶群 | [BookPageParity](BookPageParity.lean)、[BookFourPrime](BookFourPrime.lean) |
| 284 点传递作用中的四层排列、十元子群与小割 | [BookWaveCases](BookWaveCases.lean)、[BookWaveHeavy](BookWaveHeavy.lean) 与 [BookWaveCut](BookWaveCut.lean) |
| 284 点顶点传递染色必有红 B₇₀ 或蓝 B₇₂ | [BookTransitive284](BookTransitive284.lean) |
| 284 点的传递群、Sylow 子群与导列 | [BookPageAction](BookPageAction.lean)、[BookPageSolvable](BookPageSolvable.lean) 与 [BookPageNormal](BookPageNormal.lean) |
| 284 点的正规子群和拟本原性 | [BookPageMix](BookPageMix.lean)、[BookPageCentre](BookPageCentre.lean)、[BookPageQuasi](BookPageQuasi.lean) 与 [BookPageSimple](BookPageSimple.lean) |
| 284 点传递情形的子群作用和分支条件 | [BookWaveControl](BookWaveControl.lean) 和 [BookWaveSplit](BookWaveSplit.lean) |
| 71 阶循环作用对应的特征值和迹的条件，见 `Wave.special` | [BookWaveRoots](BookWaveRoots.lean)、[BookWaveMoments](BookWaveMoments.lean) 和 [BookWaveSpecial](BookWaveSpecial.lean) |
| 71 阶作用的特征空间及其纤维约束，见 `Wave.no_large` | [BookWaveFibre](BookWaveFibre.lean) 和 [BookWaveProjection](BookWaveProjection.lean) |
| 71 阶循环作用和非平凡表示维数的条件下界 | [BookCharDegree](BookCharDegree.lean)、[BookWave71](BookWave71.lean) 与 [BookWaveLower](BookWaveLower.lean) |
| 254 点的顶点传递限制 | [BookTransitive](BookTransitive.lean) 与 [BookPrimeCycles](BookPrimeCycles.lean) |
| 删去两个顶点并切换符号的限制 | [BookRigidity](BookRigidity.lean) |
| 普通完全二部图和二部 Ramsey 数 | [BookOrdinary](BookOrdinary.lean)、[BookHigher](BookHigher.lean) 与 [BookBipOdd](BookBipOdd.lean) |

三种结论用 `Book.IsBookRamsey a b N`、`Book.KTwo.IsRamsey n N` 和 `Book.Bip.IsRamsey n N` 区分。第一种要求同色书脊，第二种只要求同色的两组星边，第三种把宿主限制为完全二部图。普通完全图中两种颜色要求的邻点数分别为 a 和 b 时，使用 `Book.KTwo.Offset.IsRamsey a b N`。文件中的构造计算在 Lean 内核中校验。部分相邻页数结论还有直接核对矩阵的第二份证明，收录在本目录同级的独立专题包。

## 数据和方法的来源

对称矩阵 116 阶和 172 阶的循环差族来自 [Di Matteo、Đoković 和 Kotsireas](https://doi.org/10.1515/spma-2015-0022)。二部 472 所用的 236 阶斜矩阵数据见 [Fletcher 等人](https://www.sciencedirect.com/science/article/pii/S0012365X04002687) 和 [SageMath 的表](https://github.com/sagemath/sage/blob/develop/src/sage/combinat/matrices/hadamard_matrix.py#L3157-L3160)。

[Chung 与 Wesley 的论文附录 A](https://arxiv.org/pdf/2610.36522#page=22)记录了相邻页数的已知情况。这里的区间定理也包含已知实例。大部分小参数的循环序列取自 [Turturean 报告](https://docs.google.com/document/d/1VinXOiMov2v-Y27GTJwoAECywv2a34MH4E8qa712zJY)所链接的公开数据 `all_solutions.csv`。4 的情形直接编码 14 个顶点，其他可用循环结构的情形以两段重复位串输入。在 `Book.PackedPair.consecutive` 中，Lean 从位串自身检查和式、对称性、周期和全部非零位移的不等式。

58、60、72 的原始图取自 [Wesley 的公开图库](https://github.com/wjwesley/Ramsey-constructions/tree/main/NearlyDiagonalBooks)。58 的先行结果可查 [Bhattacharjee 的研究项目](https://github.com/anaxia-research/Breakthrough-problems-2)。本工程重新核对 230 行邻接数据。60 和 72 用带偏移的循环序列，86 的已知值由本地搜索重获。所有这些输入均以数字常量列在源码中，复查证明无需另行下载图库。

`Book.KTwo.transitive_seven` 的假设包含顶点传递性。它对七组参数排除了具备该对称性的临界染色。对没有该限制的普通问题，使用 `Book.KTwo.unresolved81` 查看尚未区分的两个端点。
