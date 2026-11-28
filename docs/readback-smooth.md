### BorelReducible

For any measurable spaces $X$ and $Y$ and any binary relations $E$ on $X$ and $D$ on $Y$, $E$ is Borel reducible to $D$ exactly when there is a measurable function $f\colon X\to Y$ such that, for every $x,y\in X$, $E(x,y)$ holds if and only if $D(f(x),f(y))$ holds. An empty source always satisfies the condition. An empty target requires an empty source.

### Smooth

For any measurable space $X$ and any binary relation $E$ on $X$, $E$ is smooth exactly when there is a measurable function $q\colon X\to\{0,1\}^{\mathbb N}$, with the target carrying the product measurable structure of discrete two-point spaces, such that for every $x,y\in X$, $E(x,y)$ holds if and only if $q(x)=q(y)$. This condition holds when $X$ is empty.

### Hypersmooth

For any measurable space $X$ and any binary relation $E$ on $X$, $E$ is hypersmooth exactly when there is a sequence $(F_n)_{n\in\mathbb N}$ of binary relations on $X$ with three properties. For each $n$, there is a measurable function $q_n\colon X\to\{0,1\}^{\mathbb N}$, with the product measurable structure on the target, such that $F_n(x,y)$ holds if and only if $q_n(x)=q_n(y)$ for all $x,y\in X$. For every $n$ and $x,y\in X$, $F_n(x,y)$ implies $F_{n+1}(x,y)$. For every $x,y\in X$, $E(x,y)$ holds if and only if there is some $n\in\mathbb N$ with $F_n(x,y)$. The sequence starts at $n=0$, and the condition holds on the empty space.
