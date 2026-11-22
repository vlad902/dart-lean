module

public import DartLean.Slop.ChainConditions.ReducedRankNilpotent
public import DartLean.Slop.Modules.LocalProjectiveFree
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Walker's theorem: a Noetherian local ring of finite global dimension is a domain modulo
its prime radical

Chatters–Hajarnavis, *Rings with Chain Conditions* (Pitman, 1980), **Theorem 10.6** in the local
case (book p. 134; "based on an idea of R. Walker"), left-handed: if `R` is a left Noetherian
local ring of finite left global dimension and `N` a nilpotent two-sided ideal with `R ⧸ N`
semiprime (the prime radical), then

* `R ⧸ N` is a domain (`isDomain_mod_of_globalDimension_lt_top`, first component), and
* `N` is `C(N)`-torsion as a left module: every `x ∈ N` has `c x = 0` with `c ∉ N`.

**Proof** (CH 10.4–10.6).  Let `ρ` be the reduced rank (`NilRank.rho`, MR 4.1.2) and `d = ρ(R)`.
A f.g. projective module is free (`exists_linearEquiv_pi_of_projective`), so by induction along a
finite f.g. free resolution `d ∣ ρ(M)` for every f.g. `M` (`dvd_rho_of_hasProjectiveDimensionLT`).
For a left ideal `I`, `ρ(I) + ρ(R/I) = d` and `d ∣ ρ(I)`, so `ρ(I) ∈ {0, d}`; `ρ(I) = 0` makes `I`
torsion, hence `I ≤ N`, and `ρ(I) = d` puts a `c ∈ C(N)` into `I`.  Additivity then makes `R ⧸ N`
uniform (`A, B ⊄ N ⇒ A ⊓ B ⊄ N`), and Goldie's condition for the uniform `R ⧸ N` gives the
domain property; finally `ρ(N) = 0` is the torsion statement. -/

namespace NilRank

variable {R : Type u} [Ring R] {N : Ideal R} {K : ℕ}

/-- **The Euler-characteristic step** (CH 10.4): over a left Noetherian local ring, `ρ(R)` divides
`ρ(M)` for every f.g. module of finite projective dimension. -/
theorem dvd_rho_of_hasProjectiveDimensionLT [IsNoetherianRing R] [IsLocalRing R] (hN : Hyp N)
    (hK : N ^ K = ⊥) (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLT (ModuleCat.of R M) (k + 1) → rho N K R ∣ rho N K M := by
  induction k with
  | zero =>
    intro M _ _ _ hM
    have : CategoryTheory.Projective (ModuleCat.of R M) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hM
    have : Module.Projective R M := (IsProjective.iff_projective (R := R) M).mpr this
    obtain ⟨m, ⟨e⟩⟩ := exists_linearEquiv_pi_of_projective (R := R) (P := M)
    rw [rho_congr e, rho_pi hN hK]
    exact Dvd.intro_left m rfl
  | succ k ih =>
    intro M _ _ _ hM
    obtain ⟨b, π, hπ⟩ := Module.Finite.exists_fin' R M
    have hker : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker π)) (k + 1) :=
      (kerShortComplex_shortExact π hπ).hasProjectiveDimensionLT_X₁ (k + 1)
        (hasProjectiveDimensionLT_pi b k) hM
    have h1 := ih (LinearMap.ker π) hker
    have h2 := rho_add hN hK (X := Fin b → R) (LinearMap.ker π)
    rw [rho_pi hN hK, rho_congr (π.quotKerEquivOfSurjective hπ)] at h2
    exact (Nat.dvd_add_right h1).mp (h2 ▸ Dvd.intro_left b rfl)

/-- **Walker / Chatters–Hajarnavis 10.6, local case.**  In a left Noetherian local ring of left
global dimension `≤ n`, with `N` a nilpotent two-sided ideal and `R ⧸ N` semiprime: `R ⧸ N` is a
domain and `N` is left `C(N)`-torsion. -/
theorem isDomain_mod_of_globalDimension_le [IsNoetherianRing R] [IsLocalRing R] {n : ℕ}
    (hgl : globalDimension.{u} R ≤ n) (N : Ideal R) [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥)
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) :
    (∀ a b : R, a * b ∈ N → a ∈ N ∨ b ∈ N) ∧ (∀ x ∈ N, ∃ c, c ∉ N ∧ c * x = 0) := by
  classical
  have hN : Hyp N := hyp_of_semiprime hsemi
  -- `1 ∉ N`
  have h1N : (1 : R) ∉ N := by
    intro h1
    have hNtop : N = ⊤ := Ideal.eq_top_of_isUnit_mem N h1 isUnit_one
    have htop : ∀ j, npow N j (⊤ : Submodule R R) = ⊤ := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [npow, ih, hNtop]; exact Submodule.top_smul _
    have := (htop K).symm.trans (npow_eq_bot hK ⊤)
    exact top_ne_bot this
  have hreg_not_mem : ∀ c, IsRegMod N c → c ∉ N := fun c hc hcN ↦
    h1N (hc.1 1 (by rwa [mul_one]))
  have htors_mem : ∀ c x, IsRegMod N c → c * x = 0 → x ∈ N := fun c x hc h ↦
    hc.1 x (by rw [h]; exact N.zero_mem)
  set d := rho N K R with hd
  have hdvd : ∀ I : Ideal R, d ∣ rk N K ⊥ I := by
    intro I
    rw [rk_bot_eq_rho]
    exact dvd_rho_of_hasProjectiveDimensionLT hN hK n I ((globalDimension_le_iff R n).mp hgl _)
  have hadd : ∀ I : Ideal R, d = rk N K ⊥ I + rk N K I ⊤ := fun I ↦
    rk_add hN K ⊥ I ⊤ bot_le le_top (npow_eq_bot hK _).le
  have hz1 : ∀ I : Ideal R, rk N K ⊥ I = 0 → I ≤ N := by
    intro I h x hx
    obtain ⟨c, hc, hcx⟩ := (rk_eq_zero_iff hN K ⊥ I bot_le (npow_eq_bot hK _).le).mp h x hx
    exact htors_mem c x hc (by simpa using hcx)
  have hz2 : ∀ I : Ideal R, rk N K I ⊤ = 0 → ∃ c ∈ I, IsRegMod N c := by
    intro I h
    obtain ⟨c, hc, hcI⟩ :=
      (rk_eq_zero_iff hN K I ⊤ le_top ((npow_eq_bot hK ⊤).le.trans bot_le)).mp h 1
        Submodule.mem_top
    exact ⟨c, by simpa using hcI, hc⟩
  have hd0 : d ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := hz2 ⊥ (by have := hadd ⊥; rw [rk_self] at this; omega)
    have : c = 0 := (Submodule.mem_bot R).mp hc0
    exact hreg_not_mem c hc (this ▸ N.zero_mem)
  -- the dichotomy `ρ(I) ∈ {0, d}`
  have hdich : ∀ I : Ideal R, ¬ I ≤ N → rk N K ⊥ I = d := by
    intro I hI
    obtain ⟨t, ht⟩ := hdvd I
    have hle := hadd I
    rcases t with _ | _ | t
    · exact absurd (hz1 I (by simpa using ht)) hI
    · simpa using ht
    · exfalso
      have : d * (t + 1 + 1) ≥ d * 2 := Nat.mul_le_mul_left d (by omega)
      omega
  have hnotle : ∀ I : Ideal R, ¬ I ≤ N → ∃ c ∈ I, IsRegMod N c := fun I hI ↦
    hz2 I (by have := hadd I; have := hdich I hI; omega)
  -- uniformity of `R ⧸ N`
  have huni : ∀ A B : Ideal R, ¬ A ≤ N → ¬ B ≤ N → ¬ A ⊓ B ≤ N := by
    intro A B hA hB
    have hAB : ¬ A ⊔ B ≤ N := fun h ↦ hA (le_sup_left.trans h)
    have e1 := rk_add hN K ⊥ A (A ⊔ B) bot_le le_sup_left (npow_eq_bot hK _).le
    have e2 := rk_inf_sup (N := N) K A B
    have e3 := rk_add hN K ⊥ (A ⊓ B) B bot_le inf_le_right (npow_eq_bot hK _).le
    rw [hdich A hA, hdich _ hAB, ← e2] at e1
    rw [hdich B hB] at e3
    have hAB' : rk N K ⊥ (A ⊓ B) = d := by omega
    obtain ⟨c, hcI, hc⟩ := hz2 (A ⊓ B) (by have := hadd (A ⊓ B); omega)
    exact fun h ↦ hreg_not_mem c hc (h hcI)
  refine ⟨fun a b hab ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    let A : Ideal R :=
      { carrier := {r | r * b ∈ N}
        add_mem' := fun hx hy ↦ by simpa [add_mul] using N.add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun r x hx ↦ by
          simpa [smul_eq_mul, mul_assoc] using N.mul_mem_left r hx }
    have hNA : N ≤ A := fun x hx ↦ N.mul_mem_right b hx
    have hAN : ¬ A ≤ N := fun h ↦ ha (h hab)
    obtain ⟨c, hcA, hc⟩ := hN.goldie A hNA fun B _ hAB ↦ by
      by_contra hB
      exact huni A B hAN hB hAB
    exact hb (hc.1 b hcA)
  · by_cases h : rk N K ⊥ N = 0
    · obtain ⟨c, hc, hcx⟩ :=
        (rk_eq_zero_iff hN K ⊥ N bot_le (npow_eq_bot hK _).le).mp h x hx
      exact ⟨c, hreg_not_mem c hc, by simpa using hcx⟩
    · exfalso
      obtain ⟨t, ht⟩ := hdvd N
      have hle := hadd N
      have hdN : rk N K ⊥ N = d := by
        rcases t with _ | _ | t
        · exact absurd (by simpa using ht) h
        · simpa using ht
        · have : d * (t + 1 + 1) ≥ d * 2 := Nat.mul_le_mul_left d (by omega)
          omega
      obtain ⟨c, hcN, hc⟩ := hz2 N (by omega)
      exact hreg_not_mem c hc hcN

end NilRank

end DartLean
