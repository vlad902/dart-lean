module

public import DartLean.Slop.RingProperties.P_126.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.Dimension.GlazGlobalDimTwo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100937` — Schreier ∧ coherent ⟹ GCD domain

**Source.**  M. Zafrullah, *On a property of pre-Schreier domains*, Comm. Algebra 15 (1987)
1895–1920, Theorem 1.1 ((1) ⟹ (2) ⟹ (3)) and Theorem 3.6 ((3) ⟹ (1)).

**Proof.**  Let `D` be a coherent Schreier domain; only the pre-Schreier half (every element
primal) of `P_126` is used, not integral closedness.

1. *(Zafrullah 1.1, (1) ⟹ (2).)*  For `x, y ∈ aD ∩ bD` there is `d ∈ aD ∩ bD` dividing both.
   Write `x = a x₁`, `y = a y₁`.  As `b ∣ a x₁`, `b = b₁ b₂` with `b₁ ∣ a`, `b₂ ∣ x₁`; write
   `a = b₁ a'`.  From `b₁ b₂ ∣ b₁ a' y₁` (and `b ≠ 0`), `b₂ ∣ a' y₁`, so `b₂ = b₃ b₄` with
   `b₃ ∣ a'`, `b₄ ∣ y₁`.  Then `d = a b₄` works.  (If `b = 0` take `d = 0`.)
2. *(1.1, (2) ⟹ (3).)*  By induction every finite subset of `aD ∩ bD` has a common divisor in
   `aD ∩ bD`.
3. *(3.6, (3) ⟹ (1).)*  Coherence makes `aD ∩ bD` finitely generated
   (`CoherentNormal.fg_inf_span_singleton_of_coherent`), so it is principal.
4. Principal intersections of principal ideals make `D` a GCD domain
   (`GlazDimTwo.isGCDMonoid_of_inf_principal`).

Since `D` is commutative the side of coherence is immaterial: the theorem is stated with DaRT's
side code `2` (left).
-/

namespace SchreierCoherent

variable {D : Type u} [CommRing D] [IsDomain D]

/-- **Zafrullah 1987, Thm 1.1 (1) ⟹ (2).**  In a pre-Schreier domain, two elements of `aD ∩ bD`
have a common divisor in `aD ∩ bD`. -/
theorem exists_dvd_of_mem_inf
    (hprimal : ∀ a b c : D, a ∣ b * c → ∃ b' c' : D, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c)
    {a b x y : D} (hx : x ∈ Ideal.span {a} ⊓ Ideal.span {b})
    (hy : y ∈ Ideal.span {a} ⊓ Ideal.span {b}) :
    ∃ d ∈ Ideal.span {a} ⊓ Ideal.span {b}, d ∣ x ∧ d ∣ y := by
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton] at hx hy ⊢
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, ⟨dvd_zero a, dvd_zero 0⟩, hx.2, hy.2⟩
  obtain ⟨⟨x₁, rfl⟩, hbx⟩ := hx
  obtain ⟨⟨y₁, rfl⟩, hby⟩ := hy
  obtain ⟨b₁, b₂, hb12, ⟨a', rfl⟩, hb2⟩ := hprimal b a x₁ hbx
  have hb1 : b₁ ≠ 0 := by rintro rfl; simp_all
  have hb2y : b₂ ∣ a' * y₁ := by
    rw [hb12, mul_assoc] at hby
    exact (mul_dvd_mul_iff_left hb1).mp hby
  obtain ⟨b₃, b₄, hb34, hb3, hb4⟩ := hprimal b₂ a' y₁ hb2y
  refine ⟨b₁ * a' * b₄, ⟨dvd_mul_right _ _, ?_⟩, ?_, ?_⟩
  · rw [hb12, hb34, mul_assoc]
    exact mul_dvd_mul_left b₁ (mul_dvd_mul_right hb3 b₄)
  · exact mul_dvd_mul_left _ ((dvd_mul_left b₄ b₃).trans (hb34 ▸ hb2))
  · exact mul_dvd_mul_left _ hb4

/-- **Zafrullah 1987, Thm 1.1 (3) + Thm 3.6 (3) ⟹ (1).**  In a pre-Schreier domain a finitely
generated intersection `aD ∩ bD` is principal. -/
theorem inf_isPrincipal_of_fg
    (hprimal : ∀ a b c : D, a ∣ b * c → ∃ b' c' : D, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c)
    {a b : D} (hfg : (Ideal.span {a} ⊓ Ideal.span {b}).FG) :
    ∃ d, Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {d} := by
  classical
  set I := Ideal.span {a} ⊓ Ideal.span {b} with hI
  obtain ⟨S, hS⟩ := hfg
  have key : ∀ T : Finset D, (T : Set D) ⊆ I → ∃ d ∈ I, ∀ s ∈ T, d ∣ s := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, I.zero_mem, by simp⟩
    | insert s T _ ih =>
      intro hT
      rw [Finset.coe_insert, Set.insert_subset_iff] at hT
      obtain ⟨d', hd'I, hd'⟩ := ih hT.2
      obtain ⟨d, hdI, hdd', hds⟩ := exists_dvd_of_mem_inf hprimal hd'I hT.1
      refine ⟨d, hdI, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hds
      · exact hdd'.trans (hd' t ht)
  have hSI : (S : Set D) ⊆ I := hS ▸ Submodule.subset_span
  obtain ⟨d, hdI, hd⟩ := key S hSI
  refine ⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hdI)⟩
  rw [← hS, Submodule.span_le]
  intro s hs
  exact Ideal.mem_span_singleton.mpr (hd s hs)

/-- **Core of T_100937.**  A coherent pre-Schreier domain is a GCD domain. -/
theorem isGCDMonoid
    (hprimal : ∀ a b c : D, a ∣ b * c → ∃ b' c' : D, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c)
    (hcoh : ∀ I : Ideal D, I.FG → Module.FinitePresentation D I) : IsGCDMonoid D :=
  GlazDimTwo.isGCDMonoid_of_inf_principal fun a b _ _ ↦
    inf_isPrincipal_of_fg hprimal (CoherentNormal.fg_inf_span_singleton_of_coherent hcoh a b)

end SchreierCoherent

variable {R : Type u} [Ring R]

/-- **T_100937** (matching `T_100937/LOG.yaml`, side codes `0:126 ∧ 2:87 ⟹ 0:123`):
*Schreier ∧ left coherent ⟹ GCD domain* (Zafrullah 1987, Thms 1.1 and 3.6). -/
@[dart_ring_theorem]
theorem T_100937 : P_126 R ∧ P_87.left R → P_123 R := by
  rintro ⟨⟨hc, h127, hprimal⟩, hcoh⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hdom : IsDomain R := h127.2.1
  exact ⟨hc, hdom, SchreierCoherent.isGCDMonoid hprimal hcoh⟩

/-- **T_100937, right-handed mirror** (`0:126 ∧ 3:87 ⟹ 0:123`). -/
theorem T_100937_right : P_126 R ∧ P_87.right R → P_123 R := by
  rintro ⟨h126, hcoh⟩
  have : IsMulCommutative R := h126.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T_100937 ⟨h126, P_87.well_defined (RingEquiv.toOpposite R).symm hcoh⟩

end DartLean
