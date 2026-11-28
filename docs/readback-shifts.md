### Increasing

The type consists of all functions $s\colon\mathbb N\to\mathbb N$ satisfying $s(n)<s(m)$ whenever $n<m$, with $0$ among the natural numbers.

### diagonalStart

For every $n\in\mathbb N$, the starting index of antidiagonal $n$ is $b(n)=\binom{n+1}{2}$ using the natural-number binomial coefficient. In particular $b(0)=0$.

### siteIndex

For every site $(i,j)\in\mathbb N^2$, the site index is $\iota(i,j)=\binom{i+j+1}{2}+j$. Thus the index of $(0,0)$ is $0$.

### diagonalStart_succ

For every $n\in\mathbb N$, $\binom{n+2}{2}=\binom{n+1}{2}+n+1$.

### diagonalStart_strictMono

For every $n,m\in\mathbb N$ with $n<m$, $\binom{n+1}{2}<\binom{m+1}{2}$.

### siteIndex_lt_iff

For every $(i,j),(k,h)\in\mathbb N^2$, the inequality $\binom{i+j+1}{2}+j<\binom{k+h+1}{2}+h$ holds if and only if either $i+j<k+h$, or $i+j=k+h$ and $j<h$.

### siteIndex_injective

For every $(i,j),(k,h)\in\mathbb N^2$, equality $\binom{i+j+1}{2}+j=\binom{k+h+1}{2}+h$ implies $(i,j)=(k,h)$.

### siteIndex_surjective

For every $n\in\mathbb N$, including $0$, there is a pair $(i,j)\in\mathbb N^2$ such that $\binom{i+j+1}{2}+j=n$.

### siteIndex_add_lt

Write $\iota(i,j)=\binom{i+j+1}{2}+j$ for $(i,j)\in\mathbb N^2$. For any $v,w\in\mathbb N^2$ and any $a\in\mathbb N^2$, if $\iota(v)<\iota(w)$, then $\iota(v+a)<\iota(w+a)$, with coordinatewise addition.

### siteEquiv

The defined bijection from $\mathbb N^2$ to $\mathbb N$ sends every pair $(i,j)$ to $\binom{i+j+1}{2}+j$.

### planarLabel

Given a strictly increasing function $s\colon\mathbb N\to\mathbb N$, its labeling of $\mathbb N^2$ assigns $s(\binom{i+j+1}{2}+j)$ to each $(i,j)\in\mathbb N^2$.

### forward

Let $I$ and $A$ be any types and let $I$ have a binary operation $+\colon I\times I\to I$. For any $a\in I$ and function $x\colon I\to A$, its forward translate by $a$ is the function $v\mapsto x(v+a)$ on $I$.

### CommonFuture

Let $I$ and $A$ be any types and let $I$ have a binary operation $+\colon I\times I\to I$. For any functions $x,y\colon I\to A$, they have a common future exactly when there are $a,b\in I$ such that $x(v+a)=y(v+b)$ for every $v\in I$. If $I$ is empty, there are no witnesses $a,b$ and the condition is false.

### IncreasingRelation

For strictly increasing functions $s,t\colon\mathbb N\to\mathbb N$, write $\iota(i,j)=\binom{i+j+1}{2}+j$ on $\mathbb N^2$. The relation holds between $s$ and $t$ exactly when there are $a,b\in\mathbb N^2$ such that $s(\iota(v+a))=t(\iota(v+b))$ for every $v\in\mathbb N^2$, with coordinatewise addition. Each shift can be $(0,0)$.

### PlanarArrays

The type consists of all functions $x\colon\mathbb N^2\to\mathbb N$ for which there is a strictly increasing $s\colon\mathbb N\to\mathbb N$ satisfying $x(i,j)=s(\binom{i+j+1}{2}+j)$ for every $(i,j)\in\mathbb N^2$.

### planarLabel_injective

For any strictly increasing $s,t\colon\mathbb N\to\mathbb N$, if $s(\binom{i+j+1}{2}+j)=t(\binom{i+j+1}{2}+j)$ for every $(i,j)\in\mathbb N^2$, then $s=t$.

### increasingShift

Let $\iota\colon\mathbb N^2\to\mathbb N$ be the bijection $\iota(i,j)=\binom{i+j+1}{2}+j$. For any $a\in\mathbb N^2$ and strictly increasing $s\colon\mathbb N\to\mathbb N$, the shift assigns the strictly increasing function $s_a\colon\mathbb N\to\mathbb N$ given by $s_a(n)=s(\iota(\iota^{-1}(n)+a))$ for every $n\in\mathbb N$, with coordinatewise addition.

### planarLabel_increasingShift

Let $\iota\colon\mathbb N^2\to\mathbb N$ be the bijection $\iota(i,j)=\binom{i+j+1}{2}+j$. For every $a,v\in\mathbb N^2$ and every strictly increasing $s\colon\mathbb N\to\mathbb N$, define $s_a(n)=s(\iota(\iota^{-1}(n)+a))$ for $n\in\mathbb N$. Then $s_a(\iota(v))=s(\iota(v+a))$, with coordinatewise addition.

### planarShift

For any $a\in\mathbb N^2$ and $x\colon\mathbb N^2\to\mathbb N$ of the form $x(i,j)=s(\binom{i+j+1}{2}+j)$ for some strictly increasing $s\colon\mathbb N\to\mathbb N$, the planar shift maps $x$ to the array $v\mapsto x(v+a)$, with coordinatewise addition. The output belongs to the same type of arrays, each of which has a representation by a strictly increasing function of the index $\binom{i+j+1}{2}+j$.

### PlanarRelation

For any arrays $x,y\colon\mathbb N^2\to\mathbb N$ each of which can be written in the form $(i,j)\mapsto s(\binom{i+j+1}{2}+j)$ for a strictly increasing $s\colon\mathbb N\to\mathbb N$, the relation holds exactly when there are $a,b\in\mathbb N^2$ with $x(v+a)=y(v+b)$ for every $v\in\mathbb N^2$, with coordinatewise addition. Each shift can be $(0,0)$.

### HasFreeTranslates

Let $I$ and $A$ be any types and let $I$ have a binary operation $+\colon I\times I\to I$. For any $x\colon I\to A$, $x$ has free translates exactly when, for every $a,b\in I$, the equality $x(v+a)=x(v+b)$ for all $v\in I$ implies $a=b$. The condition holds for every such $x$ if $I$ has at most one element.

### Quadrant

For each $d\in\mathbb N$, the quadrant $\mathbb N^d$ consists of functions from $\{0,\ldots,d-1\}$ to $\mathbb N$. At $d=0$ there is one such function, the empty tuple.

### BinaryFreeSpace

For every $d\in\mathbb N$, the space consists of all $x\colon\mathbb N^d\to\{0,1\}$ such that for every $a,b\in\mathbb N^d$, equality $x(v+a)=x(v+b)$ for every $v\in\mathbb N^d$ implies $a=b$. Addition is coordinatewise. For $d=0$ the quadrant has one point and both Boolean assignments to it satisfy the condition.

### BinaryFreeRelation

For any $d\in\mathbb N$, take $x,y\colon\mathbb N^d\to\{0,1\}$ each satisfying the following condition on its own translates. For every $a,b\in\mathbb N^d$, equality of the values at $v+a$ and $v+b$ at every $v\in\mathbb N^d$ implies $a=b$. Then $x$ and $y$ are related exactly when there exist $a,b\in\mathbb N^d$ such that $x(v+a)=y(v+b)$ for every $v\in\mathbb N^d$. Addition is coordinatewise. Zero shifts are allowed, and at $d=0$ the relation is equality of the two possible configurations.
