$$
\forall \ell\ge 3,\quad E_{\ell}^{2}\mathbin{\upharpoonright}\operatorname{Fr}(2^{\mathbb N^\ell})\text{ is not hypersmooth}.
$$

The proof continuously reduces the non-hypersmooth antidiagonal relation to the stated binary relation. For each extra source dimension needed beyond the two planar dimensions, pair the original label with the extra-coordinate tuple by an injection into the natural numbers. Equality of two translates of these new arrays forces the same extra-coordinate shift on both sides and recovers equality of the planar translates. A free planar point therefore gives a free point in the larger natural-number alphabet.

Add one final binary coordinate. For source array $x(i,q)$ the binary column is defined by

$$
Z_x(p,q,t)=\begin{cases}
0,&t>p,\\
1,&t=p,\\
\mathbf{1}_{x(t,q)=p-t-1},&t<p.
\end{cases}
$$

Translating $p$ and $t$ together preserves their difference, so source translates become binary translates. Conversely, equality of two binary translates identifies the last one in each sufficiently long column. This determines the difference of the two shifts in the marker coordinates. Below the markers the entries test individual source labels, and varying the tested label recovers a common future for the source arrays. If the source is free and both translated binary arrays came from the same point, this forces equality in the remaining shift coordinates and then in the marker coordinates. Thus the map takes values in the free subtype. Its coordinates depend on at most one source entry, so it is continuous. Hypersmoothness of the binary target would pull back along this Borel reduction and contradict the planar theorem.
