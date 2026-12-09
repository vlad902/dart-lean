module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semicommutative left FPF rings: the simultaneous trace for annihilator sums

Shared API for the rules `T_101686`, `T_101688`, `T_101689` (semicommutative left FPF rings
satisfying a finiteness hypothesis are left Ikeda–Nakayama).  This is the trace technique
for FPF rings (a finitely generated faithful module is a generator) applied to a module with
several generators at once; the statements here are this project's own, and no published statement
of these implications is known.

Let `R` be semicommutative and left FPF, `I, L` left ideals, `d` with `(I ∩ L) d = 0`, and put
`A = r(I) + r(L)` (`AnnSum I L`), a two-sided ideal.  For a finite family `f : ι → R` consider
the left module `X = (R × Rⁱ) / N` where
`N = {(-∑ᵢ uᵢ d fᵢ, (uᵢ + vᵢ)ᵢ) : uᵢ ∈ I, vᵢ ∈ L}`.  It is faithful and finitely generated, so it
is a generator; a homomorphism `X → R` with values `p` and `qᵢ` at the generators has
`qᵢ ∈ r(L)` and `qᵢ - d fᵢ p ∈ r(I)`.  Thus `p` and all `qᵢ` lie in
`D_f = {p : ∀ i, d fᵢ p ∈ A}`, and the trace of `X` is `R`.  Hence every left ideal containing
`D_f` is `R` (`eq_top_of_forall_annSum`).
-/

namespace SemicommFPFIN

variable {R : Type u} [Ring R]

/-- `AnnSum I L a` : `a ∈ r(I) + r(L)` (sum of the right annihilators of `I` and `L`). -/
def AnnSum (I L : Ideal R) (a : R) : Prop :=
  ∃ b c : R, (∀ x ∈ I, x * b = 0) ∧ (∀ x ∈ L, x * c = 0) ∧ a = b + c

theorem AnnSum.of_left {I L : Ideal R} {a : R} (h : ∀ x ∈ L, x * a = 0) : AnnSum I L a :=
  ⟨0, a, fun x _ => mul_zero x, h, (zero_add a).symm⟩

theorem AnnSum.mul_right {I L : Ideal R} {a : R} (h : AnnSum I L a) (s : R) :
    AnnSum I L (a * s) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  exact ⟨b * s, c * s, fun x hx => by rw [← mul_assoc, hb x hx, zero_mul],
    fun x hx => by rw [← mul_assoc, hc x hx, zero_mul], add_mul b c s⟩

theorem AnnSum.mul_left (hsc : P_32 R) {I L : Ideal R} {a : R} (h : AnnSum I L a) (s : R) :
    AnnSum I L (s * a) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  exact ⟨s * b, s * c, fun x hx => by rw [← mul_assoc]; exact hsc x b (hb x hx) s,
    fun x hx => by rw [← mul_assoc]; exact hsc x c (hc x hx) s, mul_add s b c⟩

theorem AnnSum.add {I L : Ideal R} {a a' : R} (h : AnnSum I L a) (h' : AnnSum I L a') :
    AnnSum I L (a + a') := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  obtain ⟨b', c', hb', hc', rfl⟩ := h'
  exact ⟨b + b', c + c', fun x hx => by rw [mul_add, hb x hx, hb' x hx, add_zero],
    fun x hx => by rw [mul_add, hc x hx, hc' x hx, add_zero], by abel⟩

theorem AnnSum.neg {I L : Ideal R} {a : R} (h : AnnSum I L a) : AnnSum I L (-a) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  exact ⟨-b, -c, fun x hx => by rw [mul_neg, hb x hx, neg_zero],
    fun x hx => by rw [mul_neg, hc x hx, neg_zero], by abel⟩

/-- `r(I) + r(L)` is exactly the decomposition in the definition of `P_106` for the pair `I, L`. -/
theorem P_106_left_iff_annSum :
    P_106.left R ↔ ∀ (I L : Ideal R) (d : R), (∀ y ∈ I ⊓ L, y * d = 0) → AnnSum I L d := by
  constructor
  · intro h I L d hd
    exact (h I L d).mp hd
  · intro h I L d
    refine ⟨h I L d, ?_⟩
    rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

section Graph

variable (I L : Ideal R) (d : R) {ι : Type} [Fintype ι] (f : ι → R)

/-- The relation submodule `N = {(-∑ uᵢ d fᵢ, (uᵢ + vᵢ)ᵢ) : uᵢ ∈ I, vᵢ ∈ L}` of `R × Rⁱ`. -/
def relSub : Submodule R (R × (ι → R)) where
  carrier := {w | ∃ u v : ι → R, (∀ j, u j ∈ I) ∧ (∀ j, v j ∈ L) ∧
    w = (-(∑ j, u j * (d * f j)), fun j => u j + v j)}
  add_mem' := by
    rintro _ _ ⟨u, v, hu, hv, rfl⟩ ⟨u', v', hu', hv', rfl⟩
    refine ⟨fun j => u j + u' j, fun j => v j + v' j, fun j => I.add_mem (hu j) (hu' j),
      fun j => L.add_mem (hv j) (hv' j), ?_⟩
    ext
    · simp [add_mul, Finset.sum_add_distrib]
      abel
    · simp; abel
  zero_mem' := ⟨0, 0, fun _ => I.zero_mem, fun _ => L.zero_mem, by ext <;> simp⟩
  smul_mem' := by
    rintro r _ ⟨u, v, hu, hv, rfl⟩
    refine ⟨fun j => r * u j, fun j => r * v j, fun j => I.mul_mem_left r (hu j),
      fun j => L.mul_mem_left r (hv j), ?_⟩
    ext
    · simp [Finset.mul_sum, mul_assoc]
    · simp [mul_add]

theorem mem_relSub {w : R × (ι → R)} : w ∈ relSub I L d f ↔
    ∃ u v : ι → R, (∀ j, u j ∈ I) ∧ (∀ j, v j ∈ L) ∧
      w = (-(∑ j, u j * (d * f j)), fun j => u j + v j) := Iff.rfl

/-- The graph module is faithful as soon as `d` kills `I ∩ L` on the right. -/
theorem faithful_graph (hd : ∀ y ∈ I ⊓ L, y * d = 0) :
    FaithfulSMul R ((R × (ι → R)) ⧸ relSub I L d f) := by
  refine ⟨fun {a a'} h => ?_⟩
  have h1 := h (Submodule.Quotient.mk ((1, 0) : R × (ι → R)))
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h1
  obtain ⟨u, v, hu, hv, he⟩ := (mem_relSub I L d f).mp h1
  have h2 : ∀ j, u j = -v j := fun j => by
    have := congrFun (congrArg Prod.snd he) j
    simp at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h3 : ∀ j, u j * d = 0 := fun j =>
    hd _ (Submodule.mem_inf.mpr ⟨hu j, by rw [h2 j]; exact L.neg_mem (hv j)⟩)
  have h4 := congrArg Prod.fst he
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_sub_mk] at h4
  have h5 : ∑ j, u j * (d * f j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [← mul_assoc, h3 j, zero_mul]
  rw [h5, neg_zero] at h4
  exact sub_eq_zero.mp h4

end Graph

/-- The colon right ideal `T = {t | d t ∈ r(I) + r(L)}`, as a left ideal of `Rᵐᵒᵖ`. -/
def colonIdeal (I L : Ideal R) (d : R) : Ideal Rᵐᵒᵖ where
  carrier := {t | AnnSum I L (d * t.unop)}
  add_mem' := fun {a b} ha hb => by
    change AnnSum I L (d * (a.unop + b.unop))
    rw [mul_add]; exact ha.add hb
  zero_mem' := by
    change AnnSum I L (d * 0)
    rw [mul_zero]; exact AnnSum.of_left fun x _ => mul_zero x
  smul_mem' := fun c t ht => by
    change AnnSum I L (d * (t.unop * c.unop))
    rw [← mul_assoc]; exact ht.mul_right _

theorem mem_colonIdeal {I L : Ideal R} {d : R} {t : Rᵐᵒᵖ} :
    t ∈ colonIdeal I L d ↔ AnnSum I L (d * t.unop) := Iff.rfl

theorem colonIdeal_ne_top {I L : Ideal R} {d : R} (hA : ¬ AnnSum I L d) :
    colonIdeal I L d ≠ ⊤ := fun h => hA (by
  have : (1 : Rᵐᵒᵖ) ∈ colonIdeal I L d := by rw [h]; trivial
  simpa using (mem_colonIdeal.mp this))

variable (hsc : P_32 R)
include hsc

/-- **Key lemma.**  In a semicommutative left FPF ring, if `(I ∩ L) d = 0` and `f` is a finite
family, then every left ideal `J` containing `D_f = {p | ∀ i, d fᵢ p ∈ r(I) + r(L)}` is the
whole ring. -/
theorem eq_top_of_forall_annSum (hfpf : P_79.left R) (I L : Ideal R) (d : R)
    (hd : ∀ y ∈ I ⊓ L, y * d = 0) {ι : Type} [Finite ι] (f : ι → R) (J : Ideal R)
    (hJ : ∀ p, (∀ j, AnnSum I L (d * f j * p)) → p ∈ J) : J = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  set N := relSub I L d f
  obtain ⟨n, g, hg⟩ := hfpf ((R × (ι → R)) ⧸ N) inferInstance (faithful_graph I L d f hd)
  -- the coordinate functionals of the `k`-th map
  set G : Fin n → (R × (ι → R) →ₗ[R] R) := fun k =>
    g.comp ((LinearMap.single R (fun _ => (R × (ι → R)) ⧸ N) k).comp N.mkQ) with hG
  have hGapp : ∀ k w, G k w = w.1 * G k (1, 0) + ∑ j, w.2 j * G k (0, Pi.single j 1) := by
    intro k w
    have : w = w.1 • ((1, 0) : R × (ι → R)) + ∑ j, w.2 j • ((0, Pi.single j 1) : R × (ι → R)) := by
      ext j
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul]
  have hker : ∀ k, ∀ u v : ι → R, (∀ j, u j ∈ I) → (∀ j, v j ∈ L) →
      -(∑ j, u j * (d * f j)) * G k (1, 0) + ∑ j, (u j + v j) * G k (0, Pi.single j 1) = 0 := by
    intro k u v hu hv
    have hmem : ((-(∑ j, u j * (d * f j)), fun j => u j + v j) : R × (ι → R)) ∈ N :=
      (mem_relSub I L d f).mpr ⟨u, v, hu, hv, rfl⟩
    have h0 : G k (-(∑ j, u j * (d * f j)), fun j => u j + v j) = 0 := by
      simp only [hG, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero N).mpr hmem, map_zero]
    rw [hGapp] at h0
    exact h0
  -- `qₖⱼ ∈ r(L)`
  have hqL : ∀ k j, ∀ x ∈ L, x * G k (0, Pi.single j 1) = 0 := by
    intro k j x hx
    have := hker k 0 (Pi.single j x) (fun _ => I.zero_mem)
      (fun j' => by by_cases h : j' = j <;> simp [h, hx, L.zero_mem])
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using this
  -- `qₖⱼ - d fⱼ pₖ ∈ r(I)`
  have hqI : ∀ k j, ∀ x ∈ I, x * (G k (0, Pi.single j 1) - d * f j * G k (1, 0)) = 0 := by
    intro k j x hx
    have := hker k (Pi.single j x) 0 (fun j' => by
        by_cases h : j' = j <;> simp [h, hx, I.zero_mem]) (fun _ => L.zero_mem)
    simp only [Pi.single_apply, Pi.zero_apply, add_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [mul_sub, ← mul_assoc, sub_eq_add_neg, ← neg_mul, ← mul_assoc]
    rw [neg_mul] at this ⊢
    simpa [mul_assoc, add_comm] using this
  have hp : ∀ k, G k (1, 0) ∈ J := fun k => hJ _ fun j => by
    refine ⟨-(G k (0, Pi.single j 1) - d * f j * G k (1, 0)), G k (0, Pi.single j 1),
      fun x hx => ?_, hqL k j, by abel⟩
    rw [mul_neg, hqI k j x hx, neg_zero]
  have hq : ∀ k j, G k (0, Pi.single j 1) ∈ J := fun k j => hJ _ fun j' => by
    have : AnnSum I L (G k (0, Pi.single j 1)) := AnnSum.of_left (hqL k j)
    simpa [mul_assoc] using (this.mul_left hsc (d * f j'))
  obtain ⟨v, hv⟩ := hg 1
  choose w hw using fun k => Submodule.Quotient.mk_surjective N (v k)
  have hsum : g v = ∑ k, G k (w k) := by
    rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hG, hw]
  rw [Ideal.eq_top_iff_one, ← hv, hsum]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [hGapp]
  exact J.add_mem (J.mul_mem_left _ (hp k)) (Ideal.sum_mem _ fun j _ => J.mul_mem_left _ (hq k j))

/-- **The test.**  A semicommutative left FPF ring is left Ikeda–Nakayama as soon as for every
`d ∈ r(I ∩ L)` outside `r(I) + r(L)` there is a finite family `f` such that
`D_f = {p | ∀ i, d fᵢ p ∈ r(I) + r(L)}` lies in a proper left ideal. -/
theorem P_106_left_of_test (hfpf : P_79.left R)
    (htest : ∀ (I L : Ideal R) (d : R), (∀ y ∈ I ⊓ L, y * d = 0) → ¬ AnnSum I L d →
      ∃ (n : ℕ) (f : Fin n → R) (J : Ideal R), J ≠ ⊤ ∧
        ∀ p, (∀ j, AnnSum I L (d * f j * p)) → p ∈ J) :
    P_106.left R := by
  rw [P_106_left_iff_annSum]
  intro I L d hd
  by_contra hA
  obtain ⟨n, f, J, hJ, hDJ⟩ := htest I L d hd hA
  exact hJ (eq_top_of_forall_annSum hsc hfpf I L d hd f J hDJ)

end SemicommFPFIN

end DartLean
