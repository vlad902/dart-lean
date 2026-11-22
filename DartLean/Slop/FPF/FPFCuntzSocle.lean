module

public import DartLean.Slop.FPF.FPFN0Helpers
public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.LinearAlgebra.InvariantBasisNumber

@[expose] public section

universe u

namespace DartLean

/-! # Countable compression along Cuntz isometries (engine of T_100751)

Left-handed throughout ("FPF" is `P_79.left`).  Re-proved on the
free module `A = Rⁿ` with `A ≅ A × Rᵏ` instead of on the matrix ring `M_p(R)`.

* `FPFCuntz.exists_isEssential_compress` — **Lemma C** (1)–(3) for modules: given `w n : G → F`,
  `v n : F → G` with `v m ∘ w n = δₘₙ`, and essential `E n ≤ G`, there is an essential `E' ≤ F`
  with `w m z ∈ E' → z ∈ E m`.  (`E' = ⨁ w n (E n) ⊕ K`, `K` a complement of `⨁ range (w n)`.)
* `FPFCuntz.not_surjective_of_isEssential` — a module `F ⧸ E'` with `E'` essential is never a
  generator of a nontrivial ring (every map to `R` lands in the left singular ideal).
* `FPFCuntz.exists_core_of_fpf` — **Corollary C1** (left, countable meets): over a left FPF ring
  with `Rⁿ ≅ Rⁿ × Rᵏ`, `k > 0`, every sequence of essential left ideals has a nonzero `a` with
  `a R` inside all of them.
* `FPFCuntz.socle_ne_bot` — **Theorem H** (left): countable, nontrivial, left FPF, not IBN ⟹
  `Ring.socle R ≠ ⊥`.
-/

namespace FPFCuntz

open Module

section Compress

variable {R : Type*} [Ring R] {F G : Type*} [AddCommGroup F] [Module R F] [AddCommGroup G]
  [Module R G]

/-- An `ℕ`-indexed family of "isometries" `w n : G → F` with left inverses `v n` killing the
other members. -/
structure Isometries (R F G : Type*) [Ring R] [AddCommGroup F] [Module R F] [AddCommGroup G]
    [Module R G] where
  w : ℕ → G →ₗ[R] F
  v : ℕ → F →ₗ[R] G
  vw : ∀ m n x, v m (w n x) = if m = n then x else 0

variable (I : Isometries R F G)

/-- The internal direct sum `⨁ range (w n)`. -/
def W : Submodule R F := ⨆ n, LinearMap.range (I.w n)

/-- `⨁ w n (E n)`. -/
def U (E : ℕ → Submodule R G) : Submodule R F := ⨆ n, (E n).map (I.w n)

theorem U_le_W (E : ℕ → Submodule R G) : U I E ≤ W I :=
  iSup_mono fun _ => LinearMap.map_le_range

theorem map_v_U_le (E : ℕ → Submodule R G) (m : ℕ) : (U I E).map (I.v m) ≤ E m := by
  rw [U, Submodule.map_iSup]
  refine iSup_le fun n => ?_
  rw [← Submodule.map_comp]
  rintro _ ⟨x, hx, rfl⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, I.vw]
  split_ifs with h
  · subst h; exact hx
  · exact (E m).zero_mem

/-- Elements of `⨁ range (w n)` are finite sums of their components. -/
theorem eq_sum_of_mem_W {y : F} (hy : y ∈ W I) :
    ∃ N, ∀ N' ≥ N, y = ∑ k ∈ Finset.range N', I.w k (I.v k y) := by
  refine Submodule.iSup_induction (fun n => LinearMap.range (I.w n))
    (motive := fun y => ∃ N, ∀ N' ≥ N, y = ∑ k ∈ Finset.range N', I.w k (I.v k y)) hy ?_ ?_ ?_
  · intro n y hy
    obtain ⟨z, rfl⟩ := hy
    refine ⟨n + 1, fun N' hN' => ?_⟩
    rw [Finset.sum_eq_single n]
    · simp [I.vw]
    · intro k _ hk
      simp [I.vw, hk]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · exact ⟨0, fun _ _ => by simp⟩
  · intro a b ha hb
    obtain ⟨Na, hNa⟩ := ha
    obtain ⟨Nb, hNb⟩ := hb
    refine ⟨max Na Nb, fun N' hN' => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← hNa N' (le_of_max_le_left hN'), ← hNb N' (le_of_max_le_right hN')]

/-- Pushing a nonzero element of `F` so that its first `N` components land in `E k`. -/
theorem exists_smul_components_mem {E : ℕ → Submodule R G} (hE : ∀ n, IsEssential (E n))
    (N : ℕ) {y : F} (hy : y ≠ 0) :
    ∃ r : R, r • y ≠ 0 ∧ ∀ k < N, r • I.v k y ∈ E k := by
  induction N with
  | zero => exact ⟨1, by simpa using hy, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨r, hr0, hr⟩ := ih
    by_cases hz : I.v N (r • y) = 0
    · refine ⟨r, hr0, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hr k hk
      · rw [← map_smul, hz]; exact (E k).zero_mem
    · obtain ⟨s, hs0, hsE⟩ :=
        exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr (hE N)) trivial hz
      refine ⟨s * r, ?_, fun k hk => ?_⟩
      · intro h0
        apply hs0
        rw [← map_smul, ← mul_smul, h0, map_zero]
      · rw [mul_smul]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact (E k).smul_mem s (hr k hk)
        · rwa [map_smul] at hsE

/-- `⨁ w n (E n)` is essential in `⨁ range (w n)`. -/
theorem isEssentialIn_U_W {E : ℕ → Submodule R G} (hE : ∀ n, IsEssential (E n)) :
    IsEssentialIn (U I E) (W I) := by
  refine ⟨U_le_W I E, fun K hKW hK0 hcon => ?_⟩
  obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨N, hN⟩ := eq_sum_of_mem_W I (hKW hyK)
  obtain ⟨r, hr0, hr⟩ := exists_smul_components_mem I hE N hy0
  refine hr0 ?_
  have hmem : r • y ∈ U I E ⊓ K := by
    refine ⟨?_, K.smul_mem r hyK⟩
    rw [hN N le_rfl, Finset.smul_sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [← map_smul]
    exact (le_iSup (fun n => (E n).map (I.w n)) k)
      (Submodule.mem_map_of_mem (hr k (Finset.mem_range.mp hk)))
  rw [hcon] at hmem
  simpa using hmem

/-- **Lemma C (countable compression)**, module form. -/
theorem exists_isEssential_compress {E : ℕ → Submodule R G} (hE : ∀ n, IsEssential (E n)) :
    ∃ E' : Submodule R F, IsEssential E' ∧ ∀ m z, I.w m z ∈ E' → z ∈ E m := by
  obtain ⟨K, hK⟩ := exists_maximal_disjoint (W I)
  have hKK : IsEssentialIn K K :=
    ⟨le_rfl, fun L hL hL0 => by rwa [inf_eq_right.mpr hL]⟩
  have h1 : IsEssentialIn (U I E ⊔ K) (W I ⊔ K) :=
    (isEssentialIn_U_W I hE).sup_disjoint hKK hK.1
  have h2 : IsEssentialIn (W I ⊔ K) ⊤ :=
    isEssentialIn_top_iff.mpr (isEssential_sup_of_maximal_disjoint hK)
  refine ⟨U I E ⊔ K, isEssentialIn_top_iff.mp (h1.trans h2), fun m z hz => ?_⟩
  obtain ⟨u, hu, k, hk, huk⟩ := Submodule.mem_sup.mp hz
  have hkW : k ∈ W I := by
    have : k = I.w m z - u := by rw [← huk]; abel
    rw [this]
    exact sub_mem ((le_iSup (fun n => LinearMap.range (I.w n)) m) ⟨z, rfl⟩) (U_le_W I E hu)
  have hk0 : k = 0 := by
    have := hK.1.le_bot ⟨hkW, hk⟩
    simpa using this
  have hwu : I.w m z = u := by rw [← huk, hk0, add_zero]
  have : I.v m (I.w m z) ∈ E m := by
    rw [hwu]; exact map_v_U_le I E m (Submodule.mem_map_of_mem hu)
  simpa [I.vw] using this

end Compress

section NonGenerator

variable {R : Type*} [Ring R] [Nontrivial R] {F : Type*} [AddCommGroup F] [Module R F]

/-- A quotient by an essential submodule is never a generator of a nontrivial ring. -/
theorem not_surjective_of_isEssential {E : Submodule R F} (hE : IsEssential E) (n : ℕ)
    (f : (Fin n → F ⧸ E) →ₗ[R] R) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨y, hy⟩ := hf 1
  choose u hu using fun i => Submodule.Quotient.mk_surjective E (y i)
  let P : Submodule R (Fin n → F) := Submodule.pi Set.univ fun _ => E
  have hP : IsEssential P := by
    refine isEssential_of_forall_exists_smul fun x hx => ?_
    obtain ⟨r, hr0, hr⟩ := FPFN0.exists_smul_forall_mem hE x hx
    exact ⟨r, hr0, fun j _ => hr j⟩
  have hI := essential_comap (LinearMap.toSpanSingleton R (Fin n → F) u) hP
  refine hI ⊤ top_ne_bot (eq_bot_iff.mpr fun r ⟨hr, _⟩ => ?_)
  have hry : r • y = 0 := by
    funext i
    have : r • u i ∈ E := hr i trivial
    simp only [Pi.smul_apply, Pi.zero_apply, ← hu i]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact this
  have : r = 0 := by simpa [hy, hry] using (map_smul f r y).symm
  simp [this]

end NonGenerator

section Ring

variable {R : Type u} [Ring R]

/-- `ρ ∘ j = id` in `End A` gives `ρᵐ jⁿ` as a power of `j` or of `ρ`. -/
theorem pow_mul_pow_of_mul_eq_one {T : Type*} [Monoid T] {ρ j : T} (h : ρ * j = 1) (m n : ℕ) :
    ρ ^ m * j ^ n = if m ≤ n then j ^ (n - m) else ρ ^ (m - n) := by
  have base : ∀ k, ρ ^ k * j ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc ρ, h, one_mul, ih]
  split_ifs with hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [pow_add, ← mul_assoc, base, one_mul, Nat.add_sub_cancel_left]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hmn)
    rw [show n + d + 1 = (d + 1) + n by omega, pow_add, mul_assoc, base, mul_one,
      show d + 1 + n - n = d + 1 by omega]

/-- From `A ≅ A × B`, the Cuntz-type isometries `w n = j ⁿ ∘ i : B → A`, `v n = π ∘ ρ ⁿ`. -/
noncomputable def isometriesOfEquiv {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (e : A ≃ₗ[R] A × B) : Isometries R A B where
  w n := ((e.symm.toLinearMap ∘ₗ LinearMap.inl R A B : Module.End R A) ^ n) ∘ₗ
    (e.symm.toLinearMap ∘ₗ LinearMap.inr R A B)
  v n := (LinearMap.snd R A B ∘ₗ e.toLinearMap) ∘ₗ
    ((LinearMap.fst R A B ∘ₗ e.toLinearMap : Module.End R A) ^ n)
  vw m n x := by
    set j : Module.End R A := e.symm.toLinearMap ∘ₗ LinearMap.inl R A B
    set ρ : Module.End R A := LinearMap.fst R A B ∘ₗ e.toLinearMap
    have hρj : ρ * j = 1 := by ext a; simp [ρ, j]
    have hρi : ∀ b, ρ (e.symm (0, b)) = 0 := fun b => by simp [ρ]
    have hπj : ∀ a, (e (j a)).2 = 0 := fun a => by simp [j]
    change (e ((ρ ^ m) ((j ^ n) (e.symm (0, x))))).2 = _
    rw [← mul_apply_eq_comp, pow_mul_pow_of_mul_eq_one hρj]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne h1 h2)
      rw [show n - m = d + 1 by omega, pow_succ', mul_apply_eq_comp, hπj]
    · exact absurd (h2 ▸ le_rfl) h1
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (not_le.mp h1)
      rw [show m - n = d + 1 by omega, pow_succ, mul_apply_eq_comp, hρi, map_zero, map_zero]
      rfl

/-- **Corollary C1** (left, countable meets of essential left ideals): over a left FPF ring
with `Rⁿ ≅ Rⁿ × Rᵏ`, `k > 0`, any sequence `L` of essential left ideals has a nonzero `a` with
`a R ⊆ L m` for every `m`. -/
theorem exists_core_of_fpf [Nontrivial R] (hfpf : P_79.{u}.left R) {n k : ℕ} (hk : 0 < k)
    (e : (Fin n → R) ≃ₗ[R] (Fin n → R) × (Fin k → R)) {L : ℕ → Ideal R}
    (hL : ∀ m, IsEssential (L m)) :
    ∃ a : R, a ≠ 0 ∧ ∀ m (r : R), a * r ∈ L m := by
  classical
  let I := isometriesOfEquiv e
  let E : ℕ → Submodule R (Fin k → R) := fun m => Submodule.pi Set.univ fun _ => L m
  have hE : ∀ m, IsEssential (E m) := fun m => by
    refine isEssential_of_forall_exists_smul fun x hx => ?_
    obtain ⟨r, hr0, hr⟩ := FPFN0.exists_smul_forall_mem (hL m) x hx
    exact ⟨r, hr0, fun j _ => hr j⟩
  obtain ⟨E', hE', hcomp⟩ := exists_isEssential_compress I hE
  -- `A ⧸ E'` is not faithful, else it would be a generator.
  have hnf : ¬ FaithfulSMul R ((Fin n → R) ⧸ E') := by
    intro hfaith
    obtain ⟨N, f, hf⟩ := hfpf ((Fin n → R) ⧸ E') inferInstance hfaith
    exact not_surjective_of_isEssential hE' N f hf
  have : ∃ a : R, a ≠ 0 ∧ ∀ x : Fin n → R, a • x ∈ E' := by
    by_contra hcon
    push Not at hcon
    refine hnf ⟨fun {r₁ r₂} h => ?_⟩
    by_contra hne
    obtain ⟨x, hx⟩ := hcon (r₁ - r₂) (sub_ne_zero.mpr hne)
    refine hx ?_
    have := h (Submodule.Quotient.mk x)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at this
    rwa [sub_smul]
  obtain ⟨a, ha0, ha⟩ := this
  refine ⟨a, ha0, fun m r => ?_⟩
  have hz : I.w m ((a * r) • Pi.single ⟨0, hk⟩ 1) ∈ E' := by
    rw [mul_smul, map_smul]; exact ha _
  have := hcomp m _ hz ⟨0, hk⟩ trivial
  simpa using this

/-- Not IBN (over a nontrivial ring) gives `Rⁿ ≅ Rⁿ × Rᵏ` with `k > 0`. -/
theorem exists_equiv_prod_of_not_ibn (h : ¬ InvariantBasisNumber R) :
    ∃ n k : ℕ, 0 < k ∧ Nonempty ((Fin n → R) ≃ₗ[R] (Fin n → R) × (Fin k → R)) := by
  have : ∃ n m : ℕ, n < m ∧ Nonempty ((Fin n → R) ≃ₗ[R] (Fin m → R)) := by
    by_contra hcon
    push Not at hcon
    refine h ⟨fun {n m} e => ?_⟩
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · exact absurd ⟨e⟩ (not_nonempty_iff.mpr (hcon n m hnm))
    · rfl
    · exact absurd ⟨e.symm⟩ (not_nonempty_iff.mpr (hcon m n hmn))
  obtain ⟨n, m, hnm, ⟨e⟩⟩ := this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  have e₂ : (Fin (n + (k + 1)) → R) ≃ₗ[R] (Fin n → R) × (Fin (k + 1) → R) :=
    (LinearEquiv.funCongrLeft R R (finSumFinEquiv (m := n) (n := k + 1))) ≪≫ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin (k + 1)) R R)
  exact ⟨n, k + 1, Nat.succ_pos k, ⟨e ≪≫ₗ e₂⟩⟩

/-- **Theorem H** (left-handed, via `Rⁿ ≅ Rⁿ × Rᵏ` instead of `M_p(R)`):
a countable nontrivial left FPF ring without IBN has nonzero left socle. -/
theorem socle_ne_bot [Nontrivial R] [Countable R] (hfpf : P_79.{u}.left R)
    (hibn : ¬ InvariantBasisNumber R) : Ring.socle R ≠ ⊥ := by
  classical
  intro hsoc
  obtain ⟨n, k, hk, ⟨e⟩⟩ := exists_equiv_prod_of_not_ibn hibn
  -- every nonzero `r` avoids some essential left ideal
  have hsel : ∀ r : R, r ≠ 0 → ∃ L : Ideal R, IsEssential L ∧ r ∉ L := by
    intro r hr
    by_contra hcon
    push Not at hcon
    have hle : (⨅ L : {L : Ideal R // IsEssential L}, (L : Ideal R)) ≤ Ring.socle R :=
      le_socle_of_le_forall_isEssential fun L hL => iInf_le_of_le ⟨L, hL⟩ le_rfl
    have hmem : r ∈ ⨅ L : {L : Ideal R // IsEssential L}, (L : Ideal R) :=
      Submodule.mem_iInf _ |>.mpr fun L => hcon L L.property
    have := hle hmem
    rw [hsoc] at this
    exact hr ((Submodule.mem_bot R).mp this)
  let Lsel : R → Ideal R := fun r => if h : r ≠ 0 then (hsel r h).choose else ⊤
  have hLsel : ∀ r, IsEssential (Lsel r) := fun r => by
    by_cases h : r ≠ 0
    · simpa [Lsel, h] using (hsel r h).choose_spec.1
    · rw [show Lsel r = ⊤ from dite_eq_right h]; exact isEssential_top
  obtain ⟨g, hg⟩ := exists_surjective_nat R
  obtain ⟨a, ha0, ha⟩ := exists_core_of_fpf hfpf hk e (L := fun m => Lsel (g m))
    fun m => hLsel _
  obtain ⟨m, rfl⟩ := hg a
  have h1 := ha m 1
  rw [mul_one] at h1
  have h2 := (hsel (g m) ha0).choose_spec.2
  simp only [Lsel, ne_eq, ha0, not_false_eq_true, dite_true] at h1
  exact h2 h1

end Ring

end FPFCuntz

end DartLean
