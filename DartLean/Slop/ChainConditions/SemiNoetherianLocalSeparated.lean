module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Radicals.LocalRingBasic

@[expose] public section

universe u

/-! # Local, `J`-adically separated rings are semi-Noetherian (noncommutative)

The noncommutative local form of Shock's criterion (C4): if `R` is local (so `R ⧸ J(R)` is a
division ring) and `J(R)`-adically separated, then every nonzero left ideal has a maximal
submodule (`P_176.left R`).

Separation is phrased through any descending filtration `F` of left ideals with `F 0 = ⊤`,
`J(R) · F n ⊆ F (n + 1)` and `⋂ F n = 0` (e.g. `F n = Jⁿ`), which is what is convenient for
concrete rings (`R_44`, `R_192`).

Proof: if `J N = N` then `N ⊆ F n` for all `n`, so `N = 0`.  Otherwise pick `x ∈ N ∖ J N` and a
left ideal `M` maximal among `J N ≤ M ≤ N` with `x ∉ M` (Zorn).  Any `M' ⊋ M` below `N` contains
`x`; for `y ∈ N ∖ M`, `x ∈ M + R y` gives `x = m + r y` with `r ∉ J` (else `x ∈ M`), so `r` is a
unit and `y = r⁻¹ (x - m) ∈ M'`.  Hence `M` is a maximal submodule of `N`. -/

namespace DartLean.SemiNoetherianLocalSeparated

variable {R : Type u} [Ring R]

/-- **Nakayama-type step.**  With a separated `J`-filtration, `N ≤ J N` forces `N = ⊥`. -/
theorem eq_bot_of_le_jacobson_mul (F : ℕ → Ideal R) (h0 : F 0 = ⊤)
    (hmul : ∀ n, ∀ a ∈ Ring.jacobson R, ∀ b ∈ F n, a * b ∈ F (n + 1))
    (hsep : ∀ x, (∀ n, x ∈ F n) → x = 0) {N : Ideal R} (hle : N ≤ Ring.jacobson R * N) :
    N = ⊥ := by
  have hF : ∀ n, N ≤ F n := by
    intro n
    induction n with
    | zero => rw [h0]; exact le_top
    | succ n ih => exact hle.trans (Ideal.mul_le.mpr fun a ha b hb => hmul n a ha b (ih hb))
  exact eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr (hsep x fun n => hF n hx)

/-- **(C4, local noncommutative form)**: a local ring with a separated `J(R)`-filtration of left
ideals is left semi-Noetherian. -/
theorem P_176_left_of_isLocalRing_of_filtration [IsLocalRing R] (F : ℕ → Ideal R)
    (h0 : F 0 = ⊤) (hmul : ∀ n, ∀ a ∈ Ring.jacobson R, ∀ b ∈ F n, a * b ∈ F (n + 1))
    (hsep : ∀ x, (∀ n, x ∈ F n) → x = 0) : P_176.left R := by
  intro N hN
  set J := Ring.jacobson R with hJ
  have hJN : ¬ N ≤ J * N := fun hle => hN (eq_bot_of_le_jacobson_mul F h0 hmul hsep hle)
  obtain ⟨x, hxN, hxJN⟩ := Set.not_subset.mp hJN
  have hJNle : J * N ≤ N := Ideal.mul_le.mpr fun a _ b hb => N.mul_mem_left a hb
  let S : Set (Ideal R) := {M | J * N ≤ M ∧ M ≤ N ∧ x ∉ M}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc y hy
    refine ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy), sSup_le fun z hz => (hcS hz).2.1, ?_⟩,
      fun z hz => le_sSup hz⟩
    intro hx
    obtain ⟨z, hz, hxz⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hx
    exact (hcS hz).2.2 hxz
  obtain ⟨M, -, hMmax⟩ := zorn_le_nonempty₀ S hchain (J * N) ⟨le_rfl, hJNle, hxJN⟩
  obtain ⟨⟨hJM, hMN, hxM⟩, hmaxM⟩ := hMmax
  refine ⟨M, hMN, fun h => hxM (h ▸ hxN), fun M' hMM' hM'N => ?_⟩
  by_cases hxM' : x ∈ M'
  · refine Or.inr (le_antisymm hM'N fun y hyN => ?_)
    by_contra hyM'
    have hyM : y ∉ M := fun h => hyM' (hMM' h)
    have hxy : x ∈ M ⊔ Ideal.span {y} := by
      by_contra hxy
      have hle := hmaxM ⟨hJM.trans le_sup_left,
        sup_le hMN ((Ideal.span_singleton_le_iff_mem _).mpr hyN), hxy⟩ le_sup_left
      exact hyM (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
    obtain ⟨m, hm, z, hz, hmz⟩ := Submodule.mem_sup.mp hxy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    by_cases hr : IsUnit r
    · obtain ⟨u, rfl⟩ := hr
      apply hyM'
      have : y = (↑u⁻¹ : R) * (x - m) := by
        rw [← hmz, add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact M'.mul_mem_left _ (M'.sub_mem hxM' (hMM' hm))
    · have hrJ : r ∈ J := IsLocalRing.mem_jacobson_of_not_isUnit hr
      exact hxM (hmz ▸ M.add_mem hm (hJM (Ideal.mul_mem_mul hrJ hyN)))
  · exact Or.inl (le_antisymm (hmaxM ⟨hJM.trans hMM', hM'N, hxM'⟩ hMM') hMM')

end DartLean.SemiNoetherianLocalSeparated
