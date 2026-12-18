module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Matrix.BasicIdempotentRadical
public import DartLean.Slop.FPF.CamilloExtension
public import DartLean.Slop.FPF.StrongBoundedFPF
public import DartLean.Slop.Distributive.SerialRowComparison
public import DartLean.Slop.Injectivity.InjectivityRules
public import DartLean.Slop.CSContinuous.KaschCSSemiperfect
public import DartLean.Slop.Distributive.AzumayaExchange

@[expose] public section

/-! # T_102249 — Left serial right FPF rings are right serial

**Statement.** If `R` is left serial (`P_77.left`) and right FPF (`P_79.right`), then `R` is
right serial (`P_77.right`).

**Sources.** The argument rests on
* V. Camillo, *How injective is a semiperfect f.p.f ring?*, Comm. Algebra 17 (1989) 1951–1954,
  Theorem (pp. 1951–1953), conditions 1, 2, 4, 5 for a basic semiperfect right FPF ring
  `R = ⊕ eᵢR`: cross-row extension of partial maps `eⱼR → eᵢR` (`i ≠ j`), extension of non-monic
  partial endomorphisms of `eᵢR`, uniformity of each `eᵢR`, and a nonzero two-sided ideal inside
  every nonzero right ideal. Only the direction "FPF ⟹ conditions" is used
  (`CamilloExt.exists_mul_of_pair`, `InjectivityRules.uniform_of_fpf`,
  `StrongBoundedFPF.exists_ne_zero_mul_mem`);
* S. S. Page, *Semiperfect FPF rings*, Proc. Amer. Math. Soc. 89 (1983) 395–401, Theorem 2.1
  (the splitting behind Camillo's condition 1, formalized as `PageFPF`/`SPFPF`);
* C. Faith and S. Page, *FPF Ring Theory*, LMS Lecture Note Ser. 88 (1984), Theorem 1.2D
  (Morita invariance of FPF) and 1.3E (the trace argument behind condition 5);
* Yu. A. Drozd, *Generalized uniserial rings*, Mat. Zametki 18 (1975), remark before Lemma 1
  (a one-sided serial ring is semiperfect, `T_75`).

No published source is known; the combination below is this project's own argument.

**Proof sketch** (right-handed: rows are `eᵢR`, columns are `Reᵢ`).
0. *Reduce to a basic ring* (`BasicIdem.P_77_right_of_basic_case`). A left serial ring is
   semiperfect (`T_75`). Pass to a full basic corner `eRe` (`Corner.exists_basic_idempotent`):
   left serial and right FPF descend to it (`MP_8`), and right serial comes back by Morita
   invariance (`Corner.corner_isMoritaEquivalent`, `MP_1_of_MP_2_and_MP_8`).
1. *Basic setting* (`T102249.basic_case`). The left serial decomposition gives `1 = ∑ eᵢ` with
   nonzero orthogonal idempotents whose columns `Reᵢ` are uniserial; they are local, and since
   `R/J ≅ ∏ Dᵢ`, `eᵢ R eⱼ ⊆ J` for `i ≠ j`, so the `eᵢR` (and the `Reᵢ`) are pairwise
   non-isomorphic (`BasicIdem`). Right FPF then gives, via `Rᵐᵒᵖ`: (U) rows `eᵢR` are uniform
   (`T102249.row_uniform`); (B) every nonzero `k ∈ eᵢR` contains a nonzero `y` with `Ry ⊆ kR`
   (`StrongBoundedFPF`); (E) for `u, v ∈ eᵢR`, `u ≠ 0`, a map `ur + vs ↦ ws` on `uR + vR` is a
   left multiplication killing `u` (`T102249.row_ext`, Camillo conditions 1 and 2).
2. *Comparison* (`SerialRowCmp`, no FPF). The largest two-sided ideals `Wⱼ ⊆ eⱼR` are nonzero by
   (B) and occupy a permutation of the columns. For `u ∈ eᵢReₕ`, `v ∈ eᵢReₖ` with
   `ℓ(u) ⊆ ℓ(v)`, (U), (B) and (E) produce a two-sided ideal `H ⊆ uR ∩ vR` absorbing the error
   terms of a comparison in a uniserial column, so `v ∈ uR` or `u ∈ vR`. Hence principal right
   ideals in each row are comparable, every `eᵢR` is uniserial, and `R` is right serial.
-/

namespace DartLean

universe u

open MulOpposite

namespace T102249

variable {R : Type u} [Ring R] {n : ℕ} {ε : Fin n → R}

/-- On rows: over a right FPF ring with a complete family of local idempotents, any two
nonzero elements of a row `εᵢR` have a nonzero common right multiple. -/
theorem row_uniform (h79 : P_79.{u}.right R) (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j)) (i : Fin n) (x y : R) (hx : ε i * x = x)
    (hy : ε i * y = y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : ∃ r s, x * r = y * s ∧ x * r ≠ 0 := by
  by_contra hno
  push Not at hno
  have hside : ∀ {z : R}, ε i * z = z → ∀ w ∈ (Ideal.span {op z} : Ideal Rᵐᵒᵖ),
      w * op (ε i) = w := by
    intro z hz w hw
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [mul_assoc, ← op_mul, hz]
  rcases InjectivityRules.uniform_of_fpf (R := Rᵐᵒᵖ) h79
      (BezoutPInjSerial.completeOrthogonalIdempotents_op hc)
      (fun j => KaschCS.isLocalIdempotent_op (hloc j)) i (hside hx) (hside hy)
      (fun z hz1 hz2 => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz2
        have h := hno (unop a) (unop b) (op_injective (by simpa using hb.symm))
        exact unop_injective (by simpa using h)) with h | h
  · exact hx0 (op_injective ((h _ (Ideal.mem_span_singleton_self _)).trans op_zero.symm))
  · exact hy0 (op_injective ((h _ (Ideal.mem_span_singleton_self _)).trans op_zero.symm))

/-- Camillo conditions 1 and 2 on rows, via `Rᵐᵒᵖ`: if `u, v ∈ εᵢR`, `u ≠ 0`, and
`ur + vs = 0` forces `ws = 0`, then some `d` has `du = 0` and `dv = w`. -/
theorem row_ext (h79 : P_79.{u}.right R) (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j))
    (hbasic : ∀ i j, i ≠ j → ∀ x, ε i * x * ε j ∈ Ring.jacobson R) (i : Fin n) {u v w : R}
    (hu : ε i * u = u) (hv : ε i * v = v) (hu0 : u ≠ 0)
    (hrel : ∀ r s, u * r + v * s = 0 → w * s = 0) : ∃ d, d * u = 0 ∧ d * v = w := by
  obtain ⟨d, hd1, hd2⟩ := CamilloExt.exists_mul_of_pair (R := Rᵐᵒᵖ) h79
    (BezoutPInjSerial.completeOrthogonalIdempotents_op hc)
    (fun j => KaschCS.isLocalIdempotent_op (hloc j))
    (fun _ _ h => BasicIdem.not_iso_op_of_basic hloc hbasic h) i
    (u := op u) (v := op v) (w := op w)
    (by rw [← op_mul, hu]) (by rw [← op_mul, hv]) (fun h => hu0 (op_injective h))
    (fun r s h => by
      have := hrel (unop r) (unop s) (op_injective (by simpa using h))
      exact unop_injective (by simpa using this))
  exact ⟨unop d, op_injective (by simpa using hd1), op_injective (by simpa using hd2)⟩

/-- A left serial ring has a complete family of nonzero idempotents with uniserial
principal left ideals. -/
theorem exists_serial_idempotents (h77 : P_77.left R) :
    ∃ (n : ℕ) (d : Fin n → R), CompleteOrthogonalIdempotents d ∧
      (∀ i, d i ≠ 0) ∧ ∀ i, PIRSerial.LChain (d i) := by
  classical
  obtain ⟨ι, f, hind, hsup, hch⟩ := h77
  obtain ⟨s₀, c, hcmem, hsum₀, hidem₀, horth₀⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hind hsup
  set s := s₀.filter (fun l => c l ≠ 0) with hs
  have hsub : ∀ {l}, l ∈ s → l ∈ s₀ := fun hl => (Finset.mem_filter.mp hl).1
  have hne : ∀ {l}, l ∈ s → c l ≠ 0 := fun hl => (Finset.mem_filter.mp hl).2
  have hsum : ∑ l ∈ s, c l = 1 := by rw [hs, Finset.sum_filter_ne_zero, hsum₀]
  let d : Fin s.card → R := fun i => c (s.equivFin.symm i)
  have hdc : CompleteOrthogonalIdempotents d :=
    { idem := fun i => hidem₀ _ (hsub (s.equivFin.symm i).property)
      ortho := fun i j hij => horth₀ _ (hsub (s.equivFin.symm i).property) _ fun h =>
        hij (s.equivFin.symm.injective (Subtype.ext h.symm))
      complete := by
        rw [← hsum, ← Finset.sum_coe_sort s c]
        exact Equiv.sum_comp s.equivFin.symm (fun x : s => c x) }
  refine ⟨s.card, d, hdc, fun i => hne (s.equivFin.symm i).property, fun i N N' hN hN' => ?_⟩
  have hle : Ideal.span {d i} ≤ f (s.equivFin.symm i) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem _ (hsub (s.equivFin.symm i).property)))
  exact hch _ N N' (hN.trans hle) (hN'.trans hle)

/-- The basic case: a left serial, right FPF ring whose radical quotient is a product of
division rings is right serial. -/
theorem basic_case {A : Type u} [Ring A] (h77 : P_77.left A) (h79 : P_79.{u}.right A)
    {m : ℕ} {D : Fin m → Type u} [∀ i, DivisionRing (D i)]
    (E : A ⧸ Ring.jacobson A ≃+* ∀ i, D i) : P_77.right A := by
  obtain ⟨n, d, hdc, he0, hchainL⟩ := exists_serial_idempotents h77
  have hloc : ∀ i, IsLocalIdempotent (d i) := fun i =>
    isLocalIdempotent_of_chain (hdc.idem i) (he0 i) (hchainL i)
  have hbasic : ∀ i j, i ≠ j → ∀ x, d i * x * d j ∈ Ring.jacobson A :=
    fun _ _ h => BasicIdem.mul_mem_jacobson_of_basic E hdc h
  exact SerialRowCmp.P_77_right
    ⟨hdc, he0, hchainL, row_uniform h79 hdc hloc,
      fun _ _ hk hki => StrongBoundedFPF.exists_ne_zero_mul_mem h79 hdc hloc
        (fun _ _ h => BasicIdem.not_iso_of_basic hloc hbasic h) hk hki,
      fun i _ _ _ hu hv hu0 hrel => row_ext h79 hdc hloc hbasic i hu hv hu0 hrel⟩

end T102249

variable {R : Type u} [Ring R]

/-- **T_102249** (side codes `2:77 ∧ 3:79 ⟹ 3:77`): a left serial, right FPF ring is right
serial. -/
@[dart_ring_theorem]
theorem T_102249 : P_77.left R ∧ P_79.right R → P_77.right R :=
  fun ⟨h77, h79⟩ => BasicIdem.P_77_right_of_basic_case
    T102249.basic_case h77 h79

/-- Mirror of T_102249: a right serial, left FPF ring is left serial. -/
theorem T_102249_left : P_77.right R ∧ P_79.left R → P_77.left R :=
  fun ⟨h77, h79⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_102249 (R := Rᵐᵒᵖ) ⟨h77, RingProperty.right_op_of_left R h79⟩)

end DartLean
