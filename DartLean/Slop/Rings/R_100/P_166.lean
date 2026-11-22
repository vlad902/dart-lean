module

public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.Rings.R_100.Kill
public import DartLean.Slop.Rings.R_100.Primes

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000100 × PROP_000166` (`h`-local domain): **lacks**

Pick `a ≠ c` in `I_2` and `b ≠ d` in `I_3`.  The Segre-type substitution

  `φ : x_a ↦ x_a x_c,  x_b ↦ x_b x_d,  x_c ↦ x_a x_d,  x_d ↦ x_b x_c`  (other variables fixed)

kills `x_a x_b − x_c x_d ≠ 0`, and its kernel lies in `P_2 ∩ P_3`: composing `φ` with a suitable
substitution `θ_i` gives "set the variables of `I_i` to `0`" (`ε_i`), whose kernel is `P_i`.  So
`φ` extends to `ψ : R_100 → Frac ℚ[x]`, and `ker ψ` is a nonzero prime contained in the two distinct
maximal ideals `Q_2`, `Q_3` — violating the uniqueness clause of `IsHLocal`.  (Primality of `ker ψ` comes for
free as the kernel of a map into a field.) -/

namespace R_100

open R_100

variable (prm : R_100.Param)

theorem exists_two_mem_I {i : ℕ} (hi : 2 ≤ i) : ∃ a ∈ prm.I i, ∃ a' ∈ prm.I i, a ≠ a' := by
  have h := R_100.natCast_le_card prm i
  have h2 : (2 : Cardinal) ≤ Cardinal.mk (prm.I i) :=
    le_trans (by exact_mod_cast hi) h
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩, hne⟩ := Cardinal.two_le_iff.mp h2
  exact ⟨a, ha, a', ha', fun h => hne (Subtype.ext h)⟩

variable (a b c d : ℕ)

/-- The substitution `φ`. -/
noncomputable def φ : R_100Poly →ₐ[ℚ] R_100Poly :=
  aeval fun j => by
    classical exact
      if j = a then X a * X c else if j = b then X b * X d else if j = c then X a * X d
      else if j = d then X b * X c else X j

/-- `θ₂`: undoes `φ` modulo the `a, c`-side. -/
noncomputable def θL (s : Set ℕ) : R_100Poly →ₐ[ℚ] R_100Poly :=
  aeval fun j => by
    classical exact
      if j = a then 0 else if j = b then 1 else if j = c then X d else if j = d then X b
      else if j ∈ s then 0 else X j

/-- `θ₃`: undoes `φ` modulo the `b, d`-side. -/
noncomputable def θR (t : Set ℕ) : R_100Poly →ₐ[ℚ] R_100Poly :=
  aeval fun j => by
    classical exact
      if j = a then 1 else if j = b then 0 else if j = c then X a else if j = d then X c
      else if j ∈ t then 0 else X j

variable {a b c d}

theorem θL_comp {s : Set ℕ} (ha : a ∈ s) (hc : c ∈ s) (hb : b ∉ s) (hd : d ∉ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (θL a b c d s).comp (φ a b c d) = ε s := by
  classical
  refine MvPolynomial.algHom_ext fun j => ?_
  simp only [AlgHom.comp_apply, φ, θL, ε, aeval_X]
  split_ifs <;> simp_all [eq_comm]

theorem θR_comp {t : Set ℕ} (ha : a ∉ t) (hc : c ∉ t) (hb : b ∈ t) (hd : d ∈ t)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (θR a b c d t).comp (φ a b c d) = ε t := by
  classical
  refine MvPolynomial.algHom_ext fun j => ?_
  simp only [AlgHom.comp_apply, φ, θR, ε, aeval_X]
  split_ifs <;> simp_all [eq_comm]

end R_100

/-- **`RING_000100` is not an `h`-local domain.** -/
@[dart_ring_property]
theorem not_P_166_R_100 (prm : R_100.Param) : ¬ P_166 (R_100 prm) := by
  classical
  rintro ⟨_, -, -, huniq⟩
  obtain ⟨a, ha, c, hc, hac⟩ := R_100.exists_two_mem_I prm (le_refl 2)
  obtain ⟨b, hb, d, hd, hbd⟩ := R_100.exists_two_mem_I prm (by norm_num : 2 ≤ 3)
  have hne : ∀ {x y : ℕ}, x ∈ prm.I 2 → y ∈ prm.I 3 → x ≠ y := fun hx hy hxy => by
    have := R_100.index_eq prm hx (hxy ▸ hy); omega
  have hnI3 : ∀ {x : ℕ}, x ∈ prm.I 2 → x ∉ prm.I 3 := fun hx hx3 => by
    have := R_100.index_eq prm hx hx3; omega
  have hnI2 : ∀ {x : ℕ}, x ∈ prm.I 3 → x ∉ prm.I 2 := fun hx hx2 => by
    have := R_100.index_eq prm hx hx2; omega
  have hab := hne ha hb
  have had := hne ha hd
  have hbc := (hne hc hb).symm
  have hcd := hne hc hd
  set φ := R_100.φ a b c d
  -- `ker φ ⊆ P_2 ∩ P_3`
  have hker : ∀ g, φ g = 0 → g ∈ R_100P prm 2 ∧ g ∈ R_100P prm 3 := by
    intro g hg
    constructor
    · refine R_100.mem_span_iff_ε_eq_zero.mpr ?_
      rw [← R_100.θL_comp ha hc (hnI2 hb) (hnI2 hd) hab hac had hbc hbd hcd,
        AlgHom.comp_apply]
      change R_100.θL a b c d _ (φ g) = 0
      rw [hg, map_zero]
    · refine R_100.mem_span_iff_ε_eq_zero.mpr ?_
      rw [← R_100.θR_comp (hnI3 ha) (hnI3 hc) hb hd hab hac had hbc hbd hcd,
        AlgHom.comp_apply]
      change R_100.θR a b c d _ (φ g) = 0
      rw [hg, map_zero]
  set K := FractionRing R_100Poly
  set g₀ : R_100Poly →+* K := (algebraMap R_100Poly K).comp φ.toRingHom
  have hg₀ : ∀ g, g₀ g = 0 → g ∈ R_100P prm 2 ∧ g ∈ R_100P prm 3 := fun g h =>
    hker g ((map_eq_zero_iff _ (IsFractionRing.injective R_100Poly K)).mp h)
  have hunits : ∀ y : S_100 prm, IsUnit (g₀ y) := fun y => by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    exact Set.disjoint_left.mp (R_100.disjoint_S_P prm 2) y.property (hg₀ _ h).1
  set ψ : R_100 prm →+* K := IsLocalization.lift hunits
  set A := algebraMap R_100Poly (R_100 prm)
  -- `ker ψ ⊆ Q_i` for `i = 2, 3`
  have hkerQ : ∀ x, ψ x = 0 → x ∈ R_100.Q prm 2 ∧ x ∈ R_100.Q prm 3 := by
    intro x hx
    obtain ⟨⟨g, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S_100 prm) x
    have hspec : IsLocalization.mk' (R_100 prm) g t * A t = A g := IsLocalization.mk'_spec _ _ _
    have hψg : g₀ g = 0 := by
      have := congrArg ψ hspec
      rw [map_mul, hx, zero_mul, IsLocalization.lift_eq] at this
      exact this.symm
    obtain ⟨h2, h3⟩ := hg₀ g hψg
    have key : ∀ i, g ∈ R_100P prm i →
        IsLocalization.mk' (R_100 prm) g t ∈ R_100.Q prm i := fun i hi => by
      have hAg : A g ∈ R_100.Q prm i := Ideal.mem_map_of_mem _ hi
      rw [← hspec] at hAg
      refine ((R_100.Q_isPrime prm i).mem_or_mem hAg).resolve_right fun ht => ?_
      have : (t : R_100Poly) ∈ R_100P prm i := by
        rw [← R_100.comap_Q prm i]; exact ht
      exact Set.disjoint_left.mp (R_100.disjoint_S_P prm i) t.property this
    exact ⟨key 2 h2, key 3 h3⟩
  -- `ker ψ` is a nonzero prime
  have hprime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  set f : R_100Poly := X a * X b - X c * X d
  have hφf : φ f = 0 := by
    simp only [f, φ, R_100.φ, map_sub, map_mul, aeval_X]
    simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
    ring
  have hf0 : f ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval fun j => if j = a ∨ j = b then (1 : ℚ) else 0) h0
    simp [f, hab, hac.symm, had.symm, hbd.symm] at this
  have hAf : A f ≠ 0 := by
    rw [Ne, ← map_zero A]
    exact fun h => hf0 (IsLocalization.injective (R_100 prm) (R_100.S_100_le_nonZeroDivisors prm) h)
  have hψf : ψ (A f) = 0 := by
    rw [IsLocalization.lift_eq]
    change algebraMap R_100Poly K (φ f) = 0
    rw [hφf, map_zero]
  have hbot : RingHom.ker ψ ≠ ⊥ := fun h => hAf (by
    have : A f ∈ RingHom.ker ψ := hψf
    rwa [h, Ideal.mem_bot] at this)
  obtain ⟨m, -, hm⟩ := huniq (RingHom.ker ψ) hprime hbot
  have hle : ∀ i, (i = 2 ∨ i = 3) → RingHom.ker ψ ≤ R_100.Q prm i := by
    rintro i (rfl | rfl) x hx
    · exact (hkerQ x hx).1
    · exact (hkerQ x hx).2
  have h2 := hm _ ⟨R_100.Q_isMaximal prm (R_100.nonempty_I prm (by norm_num)),
    hle 2 (Or.inl rfl)⟩
  have h3 := hm _ ⟨R_100.Q_isMaximal prm (R_100.nonempty_I prm (by norm_num)),
    hle 3 (Or.inr rfl)⟩
  have := R_100.Q_injective_of_pos prm (by norm_num) (h2.trans h3.symm)
  omega

end DartLean
