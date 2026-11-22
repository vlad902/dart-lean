module

public import DartLean.Slop.Injectivity.SelfInjective
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

namespace DartLean

/-! # Ikeda–Nakayama + P-injective + DCC on annihilators ⟹ Noetherian

Left-handed throughout:

* `P_106_left_of_injective` — a left self-injective ring is left Ikeda–Nakayama
  (Nicholson–Yousif, *Quasi-Frobenius Rings*, Cor. 1.38(1)); this is
  `exists_add_of_inf_rightAnn` repackaged.
* `exists_sum_of_leftAnn_le_of_P_95_of_P_106` — over a left P-injective, left IN ring,
  `r(l(T)) = T` for every finitely generated right ideal `T` (N&Y Lemma 1.1's induction, with
  self-injectivity replaced by exactly the two identities it uses).
* `isNoetherianRing_op_of_P_90_of_P_95_of_P_106` — adding DCC on left annihilators (`P_90.left`)
  makes `R` right Noetherian: every right ideal is the double annihilator of a finite subset.
-/

variable {R : Type u} [Ring R]

/-- **Left self-injective ⟹ left Ikeda–Nakayama** (`r(A ⊓ B) = r(A) + r(B)` for left ideals). -/
theorem P_106_left_of_injective (inj : Module.Injective R R) : P_106.left R := by
  intro B C a
  constructor
  · intro h
    obtain ⟨y, z, hyz, hy, hz⟩ := exists_add_of_inf_rightAnn inj B C h
    exact ⟨y, z, hy, hz, hyz⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- Over a left P-injective (`P_95.left`), left Ikeda–Nakayama (`P_106.left`) ring,
`r(l(a₁, …, aₙ)) = a₁R + ⋯ + aₙR`, elementwise. -/
theorem exists_sum_of_leftAnn_le_of_P_95_of_P_106 (hp : P_95.left R) (hin : P_106.left R) :
    ∀ {n : ℕ} {a : Fin n → R} {b : R},
      (∀ x : R, (∀ i, x * a i = 0) → x * b = 0) → ∃ c : Fin n → R, b = ∑ i, a i * c i := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    exact ⟨Fin.elim0, by simpa using hab 1 (fun i => i.elim0)⟩
  | succ n ih =>
    intro a b hab
    let A : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R (a 0))
    let B : Ideal R := ⨅ i : Fin n, LinearMap.ker (LinearMap.toSpanSingleton R R (a i.succ))
    have memA : ∀ x : R, x ∈ A ↔ x * a 0 = 0 := fun x => by
      simp [A, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    have memB : ∀ x : R, x ∈ B ↔ ∀ i : Fin n, x * a i.succ = 0 := fun x => by
      simp [B, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        smul_eq_mul]
    have hx : ∀ w ∈ A ⊓ B, w * b = 0 := by
      intro w hw
      refine hab w fun i => ?_
      induction i using Fin.cases with
      | zero => exact (memA w).mp hw.1
      | succ j => exact (memB w).mp hw.2 j
    obtain ⟨y, z, hy, hz, hyz⟩ := (hin A B b).mp hx
    obtain ⟨c₀, hc₀⟩ := (P_95_iff R).mp hp (a 0) y fun x hx0 => hy x ((memA x).mpr hx0)
    obtain ⟨c', hc'⟩ := ih (a := fun i => a i.succ) (b := z)
      fun x hx' => hz x ((memB x).mpr hx')
    refine ⟨Fin.cons c₀ c', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hyz, hc₀, hc']

/-- The left annihilators of subsets of `R`, as a poset of sets. -/
abbrev LeftAnnSets (R : Type u) [Ring R] : Type u :=
  {J : Set R // ∃ X : Set R, J = {a : R | ∀ x ∈ X, a * x = 0}}

/-- `P_90.left` (DCC on left annihilators) as well-foundedness of `<` on `LeftAnnSets R`. -/
theorem wellFoundedLT_leftAnnSets (h : P_90.left R) : WellFoundedLT (LeftAnnSets R) := by
  have : WellFoundedGT (LeftAnnSets R)ᵒᵈ := wellFoundedGT_of_forall_exists_succ_le fun a => by
    obtain ⟨n, hn⟩ := h (fun n => ((OrderDual.ofDual (a n) : LeftAnnSets R) : Set R))
      (fun n => (OrderDual.ofDual (a n)).property) (fun n => a.monotone (Nat.le_succ n))
    exact ⟨n, hn⟩
  exact this

/-- **DCC on left annihilators + left P-injective + left Ikeda–Nakayama ⟹ right Noetherian.**
For a right ideal `I`, choose a finite tuple `a` in `I` with `l(a)` minimal; minimality gives
`l(a) ⊆ l(s)` for every `s ∈ I`, so `s ∈ r(l(a)) = ΣaᵢR`. -/
theorem isNoetherianRing_op_of_P_90_of_P_95_of_P_106 (hd : P_90.left R) (hp : P_95.left R)
    (hin : P_106.left R) : IsNoetherianRing Rᵐᵒᵖ := by
  classical
  have hwf := wellFoundedLT_leftAnnSets hd
  refine ⟨fun I => ?_⟩
  let ann : ∀ {n : ℕ}, (Fin n → R) → LeftAnnSets R := fun {n} a =>
    ⟨{x | ∀ i, x * a i = 0}, Set.range a, by ext x; simp⟩
  let T : Set (LeftAnnSets R) :=
    {J | ∃ (n : ℕ) (a : Fin n → R), (∀ i, MulOpposite.op (a i) ∈ I) ∧ J = ann a}
  obtain ⟨J, ⟨n, a, haI, rfl⟩, hmin⟩ :=
    hwf.has_min T ⟨ann (Fin.elim0 : Fin 0 → R), 0, Fin.elim0, fun i => i.elim0, rfl⟩
  have key : ∀ s : R, MulOpposite.op s ∈ I → ∃ c : Fin n → R, s = ∑ i, a i * c i := by
    intro s hs
    refine exists_sum_of_leftAnn_le_of_P_95_of_P_106 hp hin fun x hx => ?_
    have hle : ann (Fin.cons s a) ≤ ann a := fun y hy i => by
      simpa using hy i.succ
    have heq := eq_of_le_of_not_lt hle (hmin _ ⟨n + 1, Fin.cons s a,
      fun i => Fin.cases hs (fun j => haI j) i, rfl⟩)
    have hx' : x ∈ (ann (Fin.cons s a) : Set R) := by rw [heq]; exact hx
    simpa using hx' 0
  refine ⟨(Finset.univ.image fun i => MulOpposite.op (a i)), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    exact haI i
  · intro x hx
    obtain ⟨c, hc⟩ := key x.unop (by simpa using hx)
    have : x = ∑ i, MulOpposite.op (c i) • MulOpposite.op (a i) := by
      rw [← MulOpposite.op_unop x, hc, Finset.op_sum]
      simp [smul_eq_mul]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp

/-- The right-handed packaging used by the rule: `P_90.right ∧ P_95.right ∧ P_106.right ⟹
P_64.left`. -/
theorem P_64_left_of_P_90_right_of_P_95_right_of_P_106_right (hd : P_90.right R)
    (hp : P_95.right R) (hin : P_106.right R) : P_64.left R :=
  (RingProperty.left_iff_right_op (P := P_64) R).mpr
    (isNoetherianRing_op_of_P_90_of_P_95_of_P_106 (R := Rᵐᵒᵖ) hd hp hin)

end DartLean
