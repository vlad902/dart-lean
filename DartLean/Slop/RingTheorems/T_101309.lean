module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.ChainConditions.GoldieDimension

@[expose] public section

/-! # `T_101309` — right Noetherian ∧ finite left uniform dimension ⟹ ACC on left annihilators

This project's own proof (singular target descent). Write `l(S)` for the left annihilator of
`S ⊆ R`. For a left ideal `M` put `J = l(M)`, a two-sided ideal, and call `m` *`J`-singular* if
`l(m)` is essential modulo `J`: every `a ∉ J` has a multiple `ra ∉ J` with `ram = 0`. A *bad
configuration* over `M` is a left ideal `P` and an antitone sequence of sets `V₀ ⊇ V₁ ⊇ ⋯` with
`P V₀ ⊆ M`, `J P V₀ = 0`, and the kernels `Aₖ = P ∩ l(Vₖ)` strictly increasing.

* A strictly increasing chain of left annihilators `l(r(Aₖ))` is a bad configuration over
  `M = R` (`J = 0`).
* **Descent.** Right Noetherianity gives a finite `y₁, …, y_d ∈ V₀` with `l(y) = l(V₀)`, so
  `φ : x ↦ (x yᵢ)ᵢ` embeds `P / A₀` into `Rᵈ`, of finite uniform dimension. The images of the
  `Aₖ` increase; their uniform dimensions stabilise, so from some `N` on `φ(A_N)` is essential
  in `φ(Aₖ)`. Then every `x y` with `x ∈ Aₖ`, `y ∈ V_N` is `J`-singular: for `a ∉ J` either
  `φ(ax) = 0`, or a multiple `rφ(ax) ≠ 0` lands in `φ(A_N)`, whence `rax ∈ A_N` and `ra ∉ J`
  (as `J P V₀ = 0`). So the tail is a bad configuration over the left ideal `M'` of
  `J`-singular elements of `M`, with `P' = {x ∈ P | x V_N ⊆ M'}` and `V'ₖ = V_{N+k}`.
* **Strictness.** `M ≠ 0` (a strict step of the chain produces `xy ≠ 0` in `M`), so `1 ∉ J`;
  `l(M') = l(G)` for a finite `G ⊆ M'`, and running the singularity of each `g ∈ G` in turn
  produces `r ∉ J` with `rG = 0`. Hence `l(M) ⊊ l(M')`.

Iterating gives a strictly increasing chain of two-sided ideals `l(Mₙ)`, impossible in a right
Noetherian ring. Only right ACC on two-sided ideals and on right annihilators is used, besides
finite left uniform dimension.
-/

namespace DartLean

namespace T_101309Aux

variable {R : Type*} [Ring R]

/-- The left annihilator of a set. -/
def lann (S : Set R) : Set R := {a | ∀ m ∈ S, a * m = 0}

/-- `m` is singular modulo `J`: its left annihilator is essential modulo `J`. -/
def Sing (J : Set R) (m : R) : Prop := ∀ a, a ∉ J → ∃ r, r * a ∉ J ∧ r * a * m = 0

/-- The left annihilator of a left ideal is closed under right multiplication. -/
theorem lann_mul_mem (M : Submodule R R) {j : R} (hj : j ∈ lann (M : Set R)) (c : R) :
    j * c ∈ lann (M : Set R) := fun m hm => by
  rw [mul_assoc]; exact hj _ (M.smul_mem c hm)

/-- The elements of `M` that are singular modulo `l(M)`. -/
def singSub (M : Submodule R R) : Submodule R R where
  carrier := {m | m ∈ M ∧ Sing (lann (M : Set R)) m}
  zero_mem' := ⟨M.zero_mem, fun a ha => ⟨1, by simpa using ha, by simp⟩⟩
  add_mem' := by
    rintro m₁ m₂ ⟨h₁, s₁⟩ ⟨h₂, s₂⟩
    refine ⟨M.add_mem h₁ h₂, fun a ha => ?_⟩
    obtain ⟨r₁, hr₁, e₁⟩ := s₁ a ha
    obtain ⟨r₂, hr₂, e₂⟩ := s₂ _ hr₁
    refine ⟨r₂ * r₁, by simpa [mul_assoc] using hr₂, ?_⟩
    rw [mul_add, show r₂ * r₁ * a * m₁ = r₂ * (r₁ * a * m₁) by simp [mul_assoc], e₁,
      show r₂ * r₁ * a * m₂ = r₂ * (r₁ * a) * m₂ by simp [mul_assoc], e₂, mul_zero, add_zero]
  smul_mem' := by
    rintro c m ⟨hm, s⟩
    refine ⟨M.smul_mem c hm, fun a ha => ?_⟩
    rw [smul_eq_mul]
    by_cases hac : a * c ∈ lann (M : Set R)
    · exact ⟨1, by simpa using ha, by rw [one_mul, ← mul_assoc]; exact hac m hm⟩
    · obtain ⟨r, hr, e⟩ := s _ hac
      refine ⟨r, fun hra => hr ?_, ?_⟩
      · rw [← mul_assoc]; exact lann_mul_mem M hra c
      · simpa [mul_assoc] using e

/-- The kernel `P ∩ l(V)` as a left ideal. -/
def kerSub (P : Submodule R R) (V : Set R) : Submodule R R where
  carrier := {x | x ∈ P ∧ ∀ y ∈ V, x * y = 0}
  zero_mem' := ⟨P.zero_mem, fun _ _ => zero_mul _⟩
  add_mem' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
    ⟨P.add_mem h₁ h₂, fun y hy => by rw [add_mul, e₁ y hy, e₂ y hy, add_zero]⟩
  smul_mem' := fun c x ⟨h, e⟩ =>
    ⟨P.smul_mem c h, fun y hy => by rw [smul_eq_mul, mul_assoc, e y hy, mul_zero]⟩

/-- A bad configuration over the left ideal `M`. -/
def Good (M : Submodule R R) : Prop :=
  ∃ (P : Submodule R R) (V : ℕ → Set R), Antitone V ∧
    (∀ x ∈ P, ∀ y ∈ V 0, x * y ∈ M) ∧
    (∀ j ∈ lann (M : Set R), ∀ x ∈ P, ∀ y ∈ V 0, j * x * y = 0) ∧
    StrictMono (fun k => kerSub P (V k))

/-- In a right Noetherian ring a left annihilator is that of a finite subset. -/
theorem exists_finset_lann (h : IsNoetherianRing Rᵐᵒᵖ) (S : Set R) :
    ∃ F : Finset R, ↑F ⊆ S ∧ ∀ a, (∀ y ∈ F, a * y = 0) → ∀ s ∈ S, a * s = 0 := by
  classical
  let sp : Finset R → Submodule Rᵐᵒᵖ Rᵐᵒᵖ := fun F =>
    Submodule.span Rᵐᵒᵖ (MulOpposite.op '' (F : Set R))
  obtain ⟨_, ⟨F, hFS, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr h
    {T | ∃ F : Finset R, ↑F ⊆ S ∧ T = sp F} ⟨sp ∅, ∅, by simp, rfl⟩
  refine ⟨F, hFS, fun a ha s hs => ?_⟩
  have hle : sp F ≤ sp (insert s F) :=
    Submodule.span_mono (Set.image_mono (by simp))
  have heq : sp F = sp (insert s F) := by
    by_contra hne
    exact hmax _ ⟨insert s F, by rw [Finset.coe_insert]; exact Set.insert_subset hs hFS, rfl⟩
      (lt_of_le_of_ne hle hne)
  have hs' : MulOpposite.op s ∈ sp F := by
    rw [heq]; exact Submodule.subset_span ⟨s, by simp, rfl⟩
  have key : ∀ t ∈ sp F, a * t.unop = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨y, hy, rfl⟩ := ht
      exact ha y hy
    | zero => simp
    | add u v _ _ hu hv => simp [mul_add, hu, hv]
    | smul c u _ hu => simp [smul_eq_mul, ← mul_assoc, hu]
  exact key _ hs'

/-- Finite uniform dimension: an increasing chain of submodules is eventually essential in its
later members. -/
theorem exists_isEssentialIn_of_monotone {M : Type*} [AddCommGroup M] [Module R M]
    (h : HasFiniteUniformDimension R M) (B : ℕ → Submodule R M) (hB : Monotone B) :
    ∃ N, ∀ n ≥ N, IsEssentialIn (B N) (B n) := by
  have hfin : ∀ n, udimIn (B n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (udim_ne_top h) (udimIn_le_udim _)
  let g : ℕ → ℕ := fun n => (udimIn (B n)).toNat
  have hbdd : BddAbove (Set.range g) :=
    ⟨(udim R M).toNat, by
      rintro _ ⟨n, rfl⟩
      exact ENat.toNat_le_toNat (udimIn_le_udim _) (udim_ne_top h)⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty g) hbdd
  refine ⟨N, fun n hn => ⟨hB hn, fun C hC hC0 => ?_⟩⟩
  intro hdisj
  have hgn : g n ≤ g N := hN ▸ le_csSup hbdd ⟨n, rfl⟩
  have hgle : g N ≤ g n := ENat.toNat_le_toNat (udimIn_mono (hB hn)) (hfin n)
  have heqn : udimIn (B N) = udimIn (B n) := by
    rw [← ENat.natCast_toNat (hfin N), ← ENat.natCast_toNat (hfin n)]
    exact congrArg _ (le_antisymm hgle hgn)
  obtain ⟨m, E, hE, hEN⟩ := exists_isUniformSum_isEssentialIn h (B N)
  have hdisjEC : Disjoint E C := by
    rw [disjoint_iff]
    exact eq_bot_iff.mpr fun x hx =>
      (Submodule.mem_bot R).mpr <| by
        have : x ∈ B N ⊓ C := ⟨hEN.le hx.1, hx.2⟩
        rw [hdisj] at this; exact (Submodule.mem_bot R).mp this
  have hch : HasIndepChain (m + 1) (E ⊔ C) :=
    HasIndepChain.add hdisjEC hE.hasIndepChain (hasIndepChain_one_iff.mpr hC0)
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ udimIn (B n) :=
    (hasIndepChain_le_udimIn hch).trans (udimIn_mono (sup_le (hEN.le.trans (hB hn)) hC))
  rw [← heqn, udimIn_eq_of_isUniformSum hE hEN] at h1
  exact absurd (ENat.natCast_le_natCast.mp h1) (by omega)

/-- Running the singularity of each element of a finite set in turn. -/
theorem exists_kill_finset {J : Set R} (G : Finset R) (hG : ∀ g ∈ G, Sing J g) {a : R}
    (ha : a ∉ J) : ∃ r, r * a ∉ J ∧ ∀ g ∈ G, r * a * g = 0 := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, by simpa using ha, by simp⟩
  | insert g G _ ih =>
    obtain ⟨r₁, hr₁, e₁⟩ := ih fun g' hg' => hG g' (Finset.mem_insert_of_mem hg')
    obtain ⟨r₂, hr₂, e₂⟩ := hG g (Finset.mem_insert_self g G) _ hr₁
    refine ⟨r₂ * r₁, by simpa [mul_assoc] using hr₂, fun g' hg' => ?_⟩
    rcases Finset.mem_insert.mp hg' with rfl | hg'
    · simpa [mul_assoc] using e₂
    · rw [show r₂ * r₁ * a * g' = r₂ * (r₁ * a * g') by simp [mul_assoc], e₁ g' hg', mul_zero]

/-- **Descent step.** -/
theorem step (h64 : IsNoetherianRing Rᵐᵒᵖ) (h85 : HasFiniteUniformDimension R R)
    {M : Submodule R R} (hM : Good M) :
    ∃ M' : Submodule R R, Good M' ∧ lann (M : Set R) ⊂ lann (M' : Set R) := by
  classical
  obtain ⟨P, V, hV, hPM, hJ, hA⟩ := hM
  set J := lann (M : Set R) with hJdef
  -- a finite test set for `l(V₀)`
  obtain ⟨F, hFV, hF⟩ := exists_finset_lann h64 (V 0)
  let d := F.card
  let y : Fin d → R := fun i => (F.equivFin.symm i : R)
  have hyF : ∀ a, (∀ i, a * y i = 0) → ∀ s ∈ V 0, a * s = 0 := fun a ha =>
    hF a fun z hz => by simpa [y] using ha (F.equivFin ⟨z, hz⟩)
  let φ : R →ₗ[R] (Fin d → R) :=
    LinearMap.pi fun i => LinearMap.toSpanSingleton R R (y i)
  have hφ : ∀ a i, φ a i = a * y i := fun a i => by simp [φ, smul_eq_mul]
  have hφ0 : ∀ a, φ a = 0 → ∀ s ∈ V 0, a * s = 0 := fun a ha =>
    hyF a fun i => by rw [← hφ, ha]; rfl
  have hmono : Monotone (fun k => kerSub P (V k)) := hA.monotone
  obtain ⟨N, hN⟩ := exists_isEssentialIn_of_monotone (hasFiniteUniformDimension_pi_fin h85 d)
    (fun k => (kerSub P (V k)).map φ) fun _ _ hkl => Submodule.map_mono (hmono hkl)
  have hVN : V N ⊆ V 0 := hV (Nat.zero_le N)
  -- the tail lands in the singular part
  have hsing : ∀ n ≥ N, ∀ x ∈ kerSub P (V n), ∀ z ∈ V N, Sing J (x * z) := by
    intro n hn x hx z hz a ha
    have hax : a * x ∈ kerSub P (V n) := (kerSub P (V n)).smul_mem a hx
    by_cases h0 : φ (a * x) = 0
    · exact ⟨1, by simpa using ha, by
        rw [one_mul, ← mul_assoc]; exact hφ0 _ h0 z (hVN hz)⟩
    · obtain ⟨r, hr0, hrN⟩ := exists_smul_mem_of_isEssentialIn (hN n hn)
        (Submodule.mem_map_of_mem hax) h0
      rw [← map_smul, smul_eq_mul] at hr0 hrN
      obtain ⟨w, hw, hwφ⟩ := Submodule.mem_map.mp hrN
      refine ⟨r, fun hra => hr0 ?_, ?_⟩
      · funext i
        rw [hφ, ← mul_assoc]
        exact hJ _ hra x hx.1 _ (hFV (by simp [y]))
      · have hd : φ (r * (a * x) - w) = 0 := by rw [map_sub, hwφ, sub_self]
        have hdP : r * (a * x) - w ∈ P := P.sub_mem (P.smul_mem _ hax.1) hw.1
        have := hφ0 _ hd z (hVN hz)
        rw [sub_mul, hw.2 z hz, sub_zero] at this
        simpa [mul_assoc] using this
  -- the new configuration
  let M' := singSub M
  let P' : Submodule R R :=
    { carrier := {x | x ∈ P ∧ ∀ z ∈ V N, x * z ∈ M'}
      zero_mem' := ⟨P.zero_mem, fun z _ => by simp⟩
      add_mem' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
        ⟨P.add_mem h₁ h₂, fun z hz => by rw [add_mul]; exact M'.add_mem (e₁ z hz) (e₂ z hz)⟩
      smul_mem' := fun c x ⟨h, e⟩ =>
        ⟨P.smul_mem c h, fun z hz => by
          rw [smul_eq_mul, mul_assoc]; exact M'.smul_mem c (e z hz)⟩ }
  have hker : ∀ k, kerSub P' (V (N + k)) = kerSub P (V (N + k)) := by
    intro k
    ext x
    refine ⟨fun ⟨hx, e⟩ => ⟨hx.1, e⟩, fun hx => ⟨⟨hx.1, fun z hz => ?_⟩, hx.2⟩⟩
    exact ⟨hPM x hx.1 z (hVN hz), hsing (N + k) (Nat.le_add_right N k) x hx z hz⟩
  have hGood : Good M' := by
    refine ⟨P', fun k => V (N + k), fun k l hkl => hV (Nat.add_le_add_left hkl N),
      fun x hx z hz => hx.2 z (by simpa using hz),
      fun j hj x hx z hz => by
        rw [mul_assoc]; exact hj _ (hx.2 z (by simpa using hz)), ?_⟩
    intro k l hkl
    simp only [hker]
    exact hA (Nat.add_lt_add_left hkl N)
  refine ⟨M', hGood, ⟨fun j hj m hm => hj m hm.1, fun hsub => ?_⟩⟩
  -- strictness: `1 ∉ J`, and a finite test set for `l(M')`
  have h1 : (1 : R) ∉ J := by
    intro h1J
    obtain ⟨x, hx1, hx0⟩ := IsConcreteLE.exists_of_lt (hA (Nat.zero_lt_one))
    obtain ⟨z, hz, hxz⟩ : ∃ z ∈ V 0, x * z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx0 ⟨hx1.1, hcon⟩
    exact hxz (by simpa using h1J _ (hPM x hx1.1 z hz))
  obtain ⟨G, hGM, hG⟩ := exists_finset_lann h64 (M' : Set R)
  obtain ⟨r, hr, hrG⟩ := exists_kill_finset G (fun g hg => (hGM hg).2) h1
  rw [mul_one] at hr hrG
  exact hr (hsub (hG r hrG))

end T_101309Aux

open T_101309Aux in
/-- **T_101309** (`3:64 ∧ 2:85 ⟹ 2:89`): *right Noetherian ∧ finite left uniform dimension ⟹
ACC on left annihilators.* -/
@[dart_ring_theorem]
theorem T_101309 {R : Type*} [Ring R] : P_64.right R ∧ P_85.left R → P_89.left R := by
  rintro ⟨h64, h85⟩ f hann hmono
  by_contra hcon
  push Not at hcon
  have h64' : IsNoetherianRing Rᵐᵒᵖ := h64
  have h85' : HasFiniteUniformDimension R R := h85
  -- the starting configuration over `M = R`
  have hstrict : StrictMono f := strictMono_nat_of_lt_succ fun n =>
    (hmono n).ssubset_of_not_superset (hcon n)
  have hlr : ∀ n, lann {y : R | ∀ a ∈ f n, a * y = 0} = f n := by
    intro n
    obtain ⟨X, hX⟩ := hann n
    ext a
    refine ⟨fun ha => ?_, fun ha y hy => hy a ha⟩
    rw [hX]
    exact fun x hx => ha x fun b hb => by rw [hX] at hb; exact hb x hx
  have h0 : Good (⊤ : Submodule R R) := by
    refine ⟨⊤, fun n => {y : R | ∀ a ∈ f n, a * y = 0},
      fun k l hkl y hy a ha => hy a (hstrict.monotone hkl ha),
      fun _ _ _ _ => Submodule.mem_top, fun j hj x _ y _ => ?_, ?_⟩
    · have : j = 0 := by simpa using hj 1 Submodule.mem_top
      simp [this]
    · intro k l hkl
      have hk : ∀ n, (kerSub ⊤ {y : R | ∀ a ∈ f n, a * y = 0} : Set R) =
          lann {y : R | ∀ a ∈ f n, a * y = 0} := fun n => by
        ext x; simp [kerSub, lann]
      change kerSub _ _ < kerSub _ _
      rw [← SetLike.coe_ssubset_coe, hk, hk, hlr, hlr]
      exact hstrict hkl
  -- iterate the descent
  choose g hg hlt using fun (M : {M : Submodule R R // Good M}) => step h64' h85' M.property
  let s : ℕ → {M : Submodule R R // Good M} := fun n => (fun M => ⟨g M, hg M⟩)^[n] ⟨⊤, h0⟩
  have hs : ∀ n, lann ((s n).val : Set R) ⊂ lann ((s (n + 1)).val : Set R) := fun n => by
    simp only [s, Function.iterate_succ_apply']
    exact hlt _
  let T : ℕ → Ideal Rᵐᵒᵖ := fun n =>
    { carrier := {b | b.unop ∈ lann ((s n).val : Set R)}
      zero_mem' := fun m _ => zero_mul m
      add_mem' := fun ha hb m hm => by
        simp [add_mul, ha m hm, hb m hm]
      smul_mem' := fun c b hb => by
        simpa [smul_eq_mul] using lann_mul_mem (s n).val hb c.unop }
  have hT : StrictMono T := strictMono_nat_of_lt_succ fun n => by
    refine lt_of_le_of_ne (fun b hb => (hs n).1 hb) fun heq => (hs n).2 fun a ha => ?_
    have : MulOpposite.op a ∈ T (n + 1) := ha
    rw [← heq] at this
    exact this
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ from h64') ⟨T, hT.monotone⟩
  exact (hT (Nat.lt_succ_self n)).ne (hn (n + 1) (Nat.le_succ n))

end DartLean
