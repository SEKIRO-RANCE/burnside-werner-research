# 第十一阶段渐近常数与 29 维证书

四参数协变族的渐近常数 $c^*$ 是原始整系数多项式

\[
3c^6+4c^4+20c^2-4
\]

在有理区间 $(43772432606/10^{11},43772432607/10^{11})$ 内的唯一根。区间宽 $10^{-11}$。29 维穿透率 $r(29)$ 的有理边界收紧为

\[
\frac{18643300238222800730053}{454169472784888868940343}
\le r(29)\le \frac{410495409}{10000000000}.
\]

两项均属于精确计算和解析证明。渐近常数的有限维提升使用 21 个压缩块的 102 个严格正主元；29 维下端使用严格正的原始矩阵，上端使用覆盖整个参数比率区间的有理半正定对偶。半正定指矩阵二次型对所有向量非负。 代数证书 (`stage11/asymptotic_lean/outputs/algebraic_limit.json`) · 29 维证书 (`stage11/asymptotic_lean/outputs/precision_certificate.json`)

## 精确的渐近上界

沿用第十阶段的变量 $u=d^{-1/2}$、$t,C,W=tC$ 和有界校正参数 $A,B,G,H,I,K,M$。对任何竞争的正参数分支，$0\le t\le1$，且归一化目标在 $u\to0^+$ 时与 $W$ 具有同一极限。在任何可行子序列上，盒界保证可取收敛子序列。有限矩阵合同缩放后的极限保持半正定，因此可使用十一块必要极限矩阵。其余参数分支对负向目标的缩放极限至多为零。记 $P=J-Q$，其中 $J$ 为乘积映射的矩阵表示，$Q$ 为辅助矩阵。$S=Q^{\Gamma_{\rm in}}$ 对两条输入寄存器作偏转置。 第十阶段盒界与十一块 (`stage10/peak_lean/reports/asymptotic_proof.md`)

1. $S$ 第四代表的二阶主块 $\begin{psmallmatrix}1-A&-B\\-B&1-A\end{psmallmatrix}$ 给出 $A+|B|\le1$。因此可以给 $P$ 第三代表加上正半定矩阵 $(1-A)I_3-BU$，其中 $U$ 对换前两个坐标并固定第三个坐标。得到

   \[
   P_0=\begin{pmatrix}1+H&I&I+M\\ I&1+M&H+I\\ I+M&H+I&1\end{pmatrix}\succeq0.
   \]

2. 令 $g=1+H+M+2I$，满足 $P_0\mathbf1=g\mathbf1$，故 $g\ge0$。取 $D=[(-1/3,-1/3,2/3)^\mathsf T,(1,-1,0)^\mathsf T]$ 和 $V=\begin{psmallmatrix}1&1\\1&-1\end{psmallmatrix}$。设 $T=\begin{psmallmatrix}1+M&I\\I&1+H\end{psmallmatrix}$，逐项有 $V^\mathsf T T V=D^\mathsf T P_0D+\operatorname{diag}(4g/3,0)\succeq0$。$V$ 可逆，故 $T\succeq0$。

3. $S$ 第一代表常值块取零起点索引 $(6,7,11)$，其主块等于 $\begin{psmallmatrix}-M&-I&C\\-I&-H-t&-W\\C&-W&1\end{psmallmatrix}$。对右下角单位元取 Schur 补（消去其余坐标的合同块），得到 $R=\begin{psmallmatrix}-M-C^2&CW-I\\CW-I&-H-t-W^2\end{psmallmatrix}\succeq0$。于是

   \[
   0\le \det(T+R)=(1-t)(1-C^2)-W^2,
   \qquad W^2\le \frac{t^2(1-t)}{t^2-t+1}.
   \]

右侧在 $[0,1]$ 的导数为 $-t(t^3-2t^2+4t-2)/(t^2-t+1)^2$。括号中多项式严格递增，在 0、1 异号，故其唯一根 $t_*$ 给出极大值。设 $y=t_*^2(1-t_*)/(t_*^2-t_*+1)$。以结式消去 $t_*$ 得 $3y^3+4y^2+20y-4=0$。有理根定理枚举排除该三次式的有理根，所以 $[\mathbb Q(y):\mathbb Q]=3$。$y$ 的域范数为 $4/3$，它在有理数域中没有有理平方根。因此 $y$ 在 $\mathbb Q(y)$ 中也没有平方根，$c=\sqrt y$ 的次数为六。首一最小多项式为 $c^6+(4/3)c^4+(20/3)c^2-4/3$。两端符号及区间根数由精确有理数计算验证。 矩阵恒等式与结式 (`stage11/asymptotic_lean/scripts/algebraic_limit.py`)

## 全部 21 块的有限维提升

记 $c_*=\sqrt y$、$C_*=c_*/t_*$ 和 $x=[2-t_*-(C_*-c_*)^2]^{-1}$。在代数上界点选取

\[
 A=1,\quad B=G=K=F=L=0,\quad
 H=x(1-t_*-c_*^2)-1,\quad I=x C_*c_*,\quad M=x(1-C_*^2)-1,
 \quad E=-21/40,\quad N=29/50.
\]

令 $v=u^{1/3}=d^{-1/6}$。固定 $t=t_*$，其余坐标从上述端点向第十阶段 `fam2` 参数以权重 $v$ 插值，并始终取 $W=t_*C$。所有 17 个系数由第十阶段的六式核消元定义，故收缩核等式恒成立。$t_*$ 由 $y=c_*^2$ 的有理式 $(y^2+8y)/(2(1+y+y^2))$ 给出，所以所有计算在六次实代数域 $\mathbb Q(c_*)$ 中精确进行。

在每个压缩块乘正因子 $u$ 后，把矩阵写成 $v$ 的多项式。按第十阶段方式缩放常值块，并删除 $P$ 的三处已知核坐标。代表 0 的输出字为 $(0,0)$，代表 1 的两处输出字为 $(0,1),(1,0)$。相应核向量 $\sum_i ((i,i),y)$ 在三个被删坐标上的系数分别为单位列，因而保留坐标上的半正定性可伴随核向量恢复整个块。

系数复算使用模 $v^{24}$ 的截断形式幂级数。在每一步，置换到当前首个估值最小的对角坐标，记该主元的最低非零幂为 $r<24$。与该主元相邻的非对角条目均验证了估值至少 $r$。将行条目除以主元可确定商模 $v^{24-r}$，再乘估值至少 $r$ 的列条目，得到模 $v^{24}$ 的精确 Schur 补。记下主元最早的非零系数，并以根隔离区间上的有理区间运算验证其严格为正。这样每个主元对所有充分小的正 $v$ 均严格为正。21 块共核验 102 个主元，最大估值为 16，故截断精度足够。逐块合同给出所有压缩块正定。选择各块共同适用的正邻域，即得到所有充分大整数 $d$ 的完整证书，此族的缩放目标收敛到 $c_*$。结合解析上界得 $c^*=c_*$。 完整代数回执 (`stage11/asymptotic_lean/outputs/algebraic_limit_exact.txt`)

## 有理交叉检查

29 维可行点用同样的 21 块和六式核约束复算。有限维上界沿用第十阶段的有理对偶处理：精确整数 Gram 因子给出非负对偶配对，用交换比例的二次不等式覆盖 ([0,1])。另外保留一个与代数推导独立的有理渐近夹逼，
\[
\frac{6725404055429521317}{15364475500000000000}\le c^*\le\frac{54715547}{125000000}.
\]
其下端由 $u\le 2^{-32}$ 的完整 21 块正性核验支持。上端通过十一块对偶非负配对并以必要极限矩阵锐化残差。在极限中 $0\le A\le1$、$|B|,|G|\le1-A$、$|H|,|I|,|M|\le A$。$S$ 第一代表常值块在索引 $(7,9)$ 上给出 $|K|\le-H-t\le A$，故对偶残差的上界由关于 $A$ 的一次函数两端得出。该推理用于极限上端。 有理复算回执 (`stage11/asymptotic_lean/outputs/precision_exact.txt`) · 候选生成回执 (`stage11/asymptotic_lean/outputs/precision_synthesis.txt`)

对 $\alpha_{\rm fam2}(d)=-\frac{(437/1000)u}{1+(437/640)u-(16/25)u^2}$，记录 21 块全部 102 个顺序主子式的完整有理系数。每个主子式是 $u$ 乘原压缩块后取顺序主子式，再除以原点因子 $u^k$。在 $[0,1/1024]$ 上所列全部 Bernstein 系数（多项式的非负基坐标）严格为正。 主子式数据 (`stage11/asymptotic_lean/outputs/fam2_minors.json`) · 精确算术回执 (`stage11/asymptotic_lean/outputs/fam2_exact.txt`)

## Lean 4 证明与重放状态

Lean 4 为交互式定理证明器。`Fam2Kernel` 在变量维数上检查四腿置换系数的六个复数收缩等式如何给出完整核。`RealCovariantTransfer` 直接接收实局部参数及三个半正定矩阵条件，归一化并转用已证的任意拷贝结论。`AsymptoticLower` 实例化四腿收缩核，证明缩放端点收敛到 $437/1000$，并从前沿对缩放端点的最终支配推出渐近下界。主声明的公理为 `propext`、`Classical.choice`、`Quot.sound`。 核模块 (`stage11/asymptotic_lean/lean/Fam2Kernel.lean`) · 实系数传递 (`stage11/asymptotic_lean/lean/RealCovariantTransfer.lean`) · 渐近族 (`stage11/asymptotic_lean/lean/AsymptoticLower.lean`) · 单模块回执 (`stage11/asymptotic_lean/outputs/asymptotic_lower_single_module.txt`)

协变族的端到端内核证明还需要连接 21 个压缩块的具体矩阵、102 个符号主子式和完整矩阵的半正定性，并将具体归一化输入送入 `appendix_to_main`。通用实矩阵传递已有核验，具体矩阵归一化组合在 Windows 下以访问异常退出，进程提交量 4,827,566,080 字节。渐近族本身的可行性由上面的精确计算与压缩推导认证。 矩阵组合诊断 (`stage11/asymptotic_lean/outputs/asymptotic_lower_matrix_diagnostic.txt`)

第十阶段两份导出均为 286,349,792 字节，记录 5,036,720 个表达式及 40,942 个声明段。最大的连续段（2,025,145 字节）在 `PeakWords.enumerate_compact` 结束；该证明枚举五个相位代表、29 个正标签，可到达每个对应词。较大的本地段还包括 29 维核和 `PeakSupport` 的相位支持。共享数学库依赖覆盖大量记录，且导出段只表明输出顺序，因此这些数据同时保留了局部热点和总依赖规模。历史 Comparator 的成功模式与随后子进程以 139 退出的模式使用了不同的运行环境设定，同份解文件直接内核重放已通过。额外外部核验器的历史进程提交峰值为 15,003,222,016 字节。 旧导出剖析 (`stage11/asymptotic_lean/outputs/peak_historical_export_profile.txt`) · Comparator 日志 (`stage10/master/outputs/peak_comparator_replay.txt`) · 外部故障日志 (`stage10/master/outputs/peak_external_replay.txt`)

重构将 21 个小矩阵放进 15 个代表组，每组可单独编译。对两个需拆分的代表，从唯一结构索引直接投影常值和零和坐标，删除历史各自保存的查表数组及其有限枚举等式。15 个代表组及组合 `Peak29Result` 的 16 次单模块编译全部退出 0。代表组最大 Windows 进程树提交峰值为 5,085,011,968 字节，组合模块为 4,852,834,304 字节，组合耗时 15.07 秒。根的四条主声明均使用三条标准公理。Comparator（隔离证明核验器）、独立内核重放与额外外部核验器的完整批次由主控执行。 生成器 (`stage11/asymptotic_lean/scripts/slice_peak29.py`) · 单模块回执 (`stage11/asymptotic_lean/outputs/peak29_single_modules.txt`)
