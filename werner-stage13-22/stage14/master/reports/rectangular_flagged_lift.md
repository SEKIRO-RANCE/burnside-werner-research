# 扩大输入的有理矩形提升

设原证书的输出每侧为 $e\ge2$，输入每侧为 $p$。局部 Choi 矩阵 $L,M$ 用矩阵单位编码完全正映射。假设两者是实部和虚部均有理的正定矩阵，记 $J=L\otimes M$，源为 $u=\sum_{a=1}^p |a,a\rangle$。证书满足 $J\pm Q\succeq0$、$Q^{\Gamma_{\rm in}}\succeq0$ 和 $(J-Q)(u\otimes I)=0$。设归一化输出的交换期望为 $-r<0$。

对每个 $D\ge e$，可以构造一个有理矩形乘积锚，其归一化输出为 Werner 态（由恒等和交换矩阵归一化的双体态）。设 $\varepsilon_D=1/(100D^2)$，对应的交换穿透率和 Werner 参数为

$$
r_D=(1-\varepsilon_D)^2r-\frac{1-(1-\varepsilon_D)^2}{D},\qquad
\alpha_D=-\frac{1+Dr_D}{D+r_D}.
$$

由 $0<r\le1$ 可得 $r_D\ge r-2\varepsilon_D(1+1/D)$。以历史八维证书为种子时，每个 $D\ge8$ 有 $r_D>21/500-9/25600>0.041049229489256837$。四参数协变族的全维峰值有此严格上界，因此这些扩大输入端点在所有 $D\ge8$ 均越过对应的四参数端点。以本阶段二十维证书为种子时，每个 $D\ge20$ 有 $r_D>0.071$，且 $\alpha_D\to-r$。一般一拷贝可蒸馏判据限制 $|\alpha_D|\le1/2$，所以扩大输入模型的最优幅值为 $\Theta(1)$。固定输入 $D^2$ 的六站点匹配族是更小的可行空间，其最优渐近阶仍开放。 二十维种子复算

## 输出扩张

取坐标等距嵌入 $V:\mathbb C^e\to\mathbb C^D$。在每侧作用保迹完全正映射

$$
\mathcal E(X)=(1-\varepsilon_D)VXV^*+\varepsilon_D\operatorname{Tr}(X) I_D/D.
$$

对 $J,Q$ 的每个输入矩阵元作用 $\mathcal E\otimes\mathcal E$ 得到 $J',Q'$。两个差和锥由完全正性保持。输入偏转置与输出操作交换，故 $Q'^{\Gamma_{\rm in}}\succeq0$。源核等式是 $\sum_a(J-Q)_{b,(a,a)}=0$ 的各块恒等式，对输出矩阵逐项应用该线性映射仍为零。新的 $J'$ 仍是局部乘积。两个局部矩阵含有严格正定的项 $\varepsilon_D(\operatorname{Tr}_{\rm out}L)\otimes I_D/D$ 或其 $M$ 对应项。展开两侧输出操作的四项，使用 $\operatorname{Tr}(F_D(A\otimes I_D/D))=\operatorname{Tr}(A)/D$，即得 $r_D$。

## 有限有理共同酉平均

令 $F_D$ 为交换矩阵，$\Delta=\sum_x |xx\rangle\langle xx|$。先对坐标上的四次根对角相位及排列取共同均匀平均 $T_0$。相位平均仅保留行、列坐标多重集相同的矩阵元。排列平均使三个剩余轨道各自取同一常值。因此 $T_0$ 是到 $\operatorname{span}\{I,F_D,\Delta\}$ 的正交投影。 有限平均的轨道计算

写 $B=\Delta-(I+F_D)/(D+1)$，则 $B$ 与 $I,F_D$ 正交。共同酉共轭 $C_U$ 固定 $I,F_D$，故 $T_0C_U(B)=\lambda B$，其中

$$
\lambda=\frac{\operatorname{Tr}(B^*C_U(B))}{\operatorname{Tr}(B^*B)}
=\frac{\sum_{a,b}|U_{ab}|^4-2D/(D+1)}{D-2D/(D+1)}.
$$

分子等式使用 $\operatorname{Tr}(\Delta C_U(\Delta))=\sum_{a,b}|U_{ab}|^4$。下文的有理酉矩阵给出 $\lambda<0$。取有理权重 $\mu=-\lambda/(1-\lambda)\in(0,1)$，则

$$
T=T_0\bigl[\mu\,\mathrm{Id}+(1-\mu) C_U\bigr]T_0
$$

固定 $I,F_D$，并将 $B$ 映为零。有限分支由相位矩阵、排列矩阵和 $U$ 的乘积给出，权重非负且和为一。迹和交换期望均被保留，故 $T$ 把扩张输出变为具有参数 $\alpha_D$ 的 Werner 态。

令 $W$ 为规范化离散傅里叶矩阵，$Z=(3+4\mathrm i)W/5$。由 $W^4=I$ 与 $((3+4\mathrm i)/5)^4\ne1$ 可知 $Z+I$ 可逆。设 $A=(Z-I)(Z+I)^{-1}$，则 $A^*=-A$。取 $N=64D^3$。将 $A$ 上三角的实部、虚部按 $1/N$ 网格向下取整，下三角按反厄米条件补齐，对角只取虚部。所得 $G^*=-G$，且 $\|G-A\|_F\le\sqrt2D/N$。原始取整只涉及代数数，可用有理根隔离确定。

取 $U=(I+G)(I-G)^{-1}$。反厄米性给出 $\|(I-G)x\|^2=\|x\|^2+\|Gx\|^2$。因此 $U$ 存在，有理且酉。由逆矩阵差公式，$\|U-Z\|_{\rm op}\le2\|G-A\|_{\rm op}$。酉矩阵的元素模长至多一，$x^4$ 在 $[0,1]$ 的导数至多四。于是

$$
\sum_{a,b}|U_{ab}|^4 \le 1+8\sqrt2D^3/N = 1+\sqrt2/8 <4/3\le 2D/(D+1),
$$

所需的 $\lambda<0$ 成立。

## 合并所有分支为单个乘积锚

逐分支作共同输出共轭，将分支权重并入左局部矩阵及对应的 $Q$。记结果为 $L_b,M_b,Q_b$，各分支保有三个锥和源核等式。给两侧输入附加分支编号，令 $\widetilde L=\bigoplus_b L_b$，$\widetilde M=\bigoplus_b M_b$。辅助矩阵 $\widetilde Q$ 在等编号块 $(b,b)$ 取 $Q_b$，其余块取零。

每个等编号块继承分支的正性。每个不等编号块的两个差和矩阵均为 $L_b\otimes M_c\succeq0$，输入偏转置块为零。新的最大相关源 $\sum_{b,a}|b,a;b,a\rangle$ 只在等编号块有支撑，所以源核残差为零。收缩后的输出是各分支的和，归一化后给出上述 Werner 态。两个局部直和矩阵严格正定，可以应用全拷贝矩形传递定理。 矩形全拷贝传递

