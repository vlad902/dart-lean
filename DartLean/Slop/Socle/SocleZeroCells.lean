module

public import DartLean.Slop.Socle.SocleNotDivisionRing
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

namespace DartLean

/-!
# Reading the socle cluster off a vanishing socle

`DartLean/Slop/Socle/SocleDomain.lean` already packages `socle R = ⊥` into `P_99` (true) and `P_100`
(false).  This file adds the two remaining socle-cluster cells,

* `P_98` ("the socle is a *simple* module") — false, `⊥` is not simple;
* `P_101` ("the socle is essential") — false in any nontrivial ring, `⊥ ⊓ ⊤ = ⊥`;

and the corresponding both-sided packagings for the ubiquitous DART situation "a domain that is
not a division ring" (`socle R = socle Rᵐᵒᵖ = ⊥`, `SocleNotDivisionRing.lean`), plus the
product-of-rings transfer `socle_eq_bot_of_forall_socle_eq_bot`: a product of rings each of which
has zero socle has zero socle, for an **arbitrary** (possibly infinite) index type.  That last one
is DART's recurring "it is the product of (two) domains, so it has no minimal ideals".
-/

section

variable {R : Type u} [Ring R]

/-- A ring with zero socle does not have a *simple* socle: `⊥` is not a simple module. -/
theorem not_P_98_of_socle_eq_bot (h : Ring.socle R = ⊥) : ¬ P_98.left R := by
  intro hs
  exact (isSimpleModule_iff_isAtom.1 hs).1 (by rw [h])

/-- A nontrivial ring with zero socle does not have an *essential* socle: `⊤ ≠ ⊥` but
`socle R ⊓ ⊤ = ⊥`. -/
theorem not_P_101_of_socle_eq_bot [Nontrivial R] (h : Ring.socle R = ⊥) : ¬ P_101.left R := by
  intro he
  exact he ⊤ (by simp) (by simp [h])

end

section Domain

variable {R : Type u} [Ring R] [IsDomain R]

/-- **`PROP_000099` on both sides for a domain that is not a division ring**: both socles are `⊥`,
hence finitely generated. -/
theorem P_99_of_not_isUnit {x : R} (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    P_99.left R ∧ P_99.right R :=
  ⟨P_99_of_socle_eq_bot (socle_eq_bot_of_not_isUnit hx0 hx),
    P_99_of_socle_eq_bot (socle_op_eq_bot_of_not_isUnit hx0 hx)⟩

/-- **`PROP_000100` fails on both sides for a domain that is not a division ring.** -/
theorem not_P_100_of_not_isUnit {x : R} (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    ¬ P_100.left R ∧ ¬ P_100.right R :=
  ⟨not_P_100_of_socle_eq_bot (socle_eq_bot_of_not_isUnit hx0 hx),
    not_P_100_of_socle_eq_bot (socle_op_eq_bot_of_not_isUnit hx0 hx)⟩

/-- The `P_99`/`P_100` packaging of `P_99_of_not_isUnit` through a ring hom, mirroring
`P_107_of_map_not_isUnit`. -/
theorem P_99_of_map_not_isUnit {S : Type*} [Ring S] (φ : R →+* S) {x : R}
    (h0 : φ x ≠ 0) (hu : ¬ IsUnit (φ x)) : P_99.left R ∧ P_99.right R :=
  P_99_of_not_isUnit (fun h => h0 (by rw [h, map_zero])) fun h => hu (h.map φ)

end Domain

section NsmulSeparated

/-- The `k`-torsion of a ring, as a left ideal (`k` is central). -/
def nsmulTorsion (R : Type*) [Ring R] (k : ℕ) : Ideal R where
  carrier := {x : R | k • x = 0}
  add_mem' {x y} hx hy := by
    change k • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    change k • (c • x) = 0
    rw [smul_comm, hx, smul_zero]

@[simp] theorem mem_nsmulTorsion {R : Type*} [Ring R] {k : ℕ} {x : R} :
    x ∈ nsmulTorsion R k ↔ k • x = 0 := Iff.rfl

/-- **Dichotomy for a minimal left ideal**: each of its elements is either killed by `k` or
divisible by every power of `k`.  (If `k·y ≠ 0` for `y ∈ I` then `I = R·(k·y)`, so `y` itself is
`k` times an element of `I`.) -/
theorem nsmul_eq_zero_or_forall_pow_dvd {R : Type*} [Ring R] {k : ℕ} {I : Ideal R}
    (hI : IsAtom I) {x : R} (hx : x ∈ I) :
    k • x = 0 ∨ ∀ n : ℕ, ∃ y : R, x = (k ^ n) • y := by
  have key : ∀ n : ℕ, (∃ y ∈ I, x = (k ^ n) • y) ∨ k • x = 0 := by
    intro n
    induction n with
    | zero => exact Or.inl ⟨x, hx, by simp⟩
    | succ n ih =>
        rcases ih with ⟨y, hyI, hxy⟩ | h
        · by_cases hky : k • y = 0
          · refine Or.inr ?_
            rw [hxy, smul_comm, hky, smul_zero]
          · have hspan : Ideal.span {k • y} = I := eq_span_of_isAtom hI (nsmul_mem hyI k) hky
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸ hyI)
            refine Or.inl ⟨c • y, Submodule.smul_mem _ _ hyI, ?_⟩
            have hstep : (k ^ (n + 1)) • (c • y) = (k ^ n) • y := by
              rw [pow_succ, mul_nsmul, smul_comm (k : ℕ) (k ^ n : ℕ) (c • y), smul_comm k c y, hc]
            rw [hxy, hstep]
        · exact Or.inr h
  by_cases h : k • x = 0
  · exact Or.inl h
  · refine Or.inr fun n => ?_
    rcases key n with ⟨y, -, hy⟩ | h'
    · exact ⟨y, hy⟩
    · exact absurd h' h

/-- **If `k`-divisibility to all orders forces `k`-torsion, the whole socle is `k`-torsion.**  For
`RING_000195` (`k = 2`) this bounds the socle inside the `2`-torsion part without computing it,
which is enough to refute essentiality; for a `k`-adically separated torsion-free ring it gives
`socle = ⊥` again. -/
theorem socle_le_nsmulTorsion {R : Type*} [Ring R] {k : ℕ}
    (hsep : ∀ x : R, (∀ n : ℕ, ∃ y : R, x = (k ^ n) • y) → k • x = 0) :
    Ring.socle R ≤ nsmulTorsion R k := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun I hI x hx => ?_
  rcases nsmul_eq_zero_or_forall_pow_dvd hI hx with h | h
  · exact h
  · exact hsep x h

/-- **A ring whose additive group is `k`-torsion-free and `k`-adically separated has zero socle.**

If `I` is a minimal left ideal and `0 ≠ b ∈ I`, then `k·b ≠ 0` lies in `I`, so `I = R·(k·b)` and
`b = c·(k·b) = k·(c·b)` with `c·b ∈ I`; iterating, `b` is divisible by `kⁿ` for every `n`.  So a
ring whose additive group has `⋂ₙ kⁿR = 0` (e.g. a subgroup of a finite-rank free abelian group,
as for `RING_000206`, the Kronecker algebra `Γ₂(ℤ)`) has no minimal left ideals at all.

Note the hypotheses only involve the *additive* group of `R`, so they hold for `Rᵐᵒᵖ` verbatim:
one application settles both sides. -/
theorem socle_eq_bot_of_nsmul_separated {R : Type*} [Ring R] {k : ℕ}
    (hk : ∀ y : R, k • y = 0 → y = 0)
    (hsep : ∀ b : R, b ≠ 0 → ∃ n : ℕ, ∀ y : R, b ≠ (k ^ n) • y) :
    Ring.socle R = ⊥ := by
  rw [socle_eq_sSup_atoms]
  refine sSup_eq_bot.mpr fun I hI => absurd hI ?_
  intro hatom
  obtain ⟨b, hbI, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hatom.1
  have key : ∀ n : ℕ, ∃ y ∈ I, b = (k ^ n) • y := by
    intro n
    induction n with
    | zero => exact ⟨b, hbI, by simp⟩
    | succ n ih =>
        obtain ⟨y, hyI, hby⟩ := ih
        have hy0 : y ≠ 0 := by
          rintro rfl
          exact hb0 (by simpa using hby)
        have hky : k • y ≠ 0 := fun h => hy0 (hk y h)
        have hkyI : k • y ∈ I := nsmul_mem hyI k
        have hspan : Ideal.span {k • y} = I := eq_span_of_isAtom hatom hkyI hky
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸ hyI)
        refine ⟨c • y, Submodule.smul_mem _ _ hyI, ?_⟩
        have hcy : c • (k • y) = y := hc
        have : (k ^ (n + 1)) • (c • y) = (k ^ n) • (k • (c • y)) := by
          rw [pow_succ, mul_comm (k ^ n) k, mul_nsmul]
        rw [this, show k • (c • y) = c • (k • y) from (smul_comm c k y).symm, hcy, ← hby]
  obtain ⟨n, hn⟩ := hsep b hb0
  obtain ⟨y, _, hy⟩ := key n
  exact hn y hy

/-- The witness for `socle_eq_bot_of_nsmul_separated` in `ℤ`: a nonzero integer is not divisible
by `2ⁿ` for `n` large. -/
theorem int_exists_not_two_pow_nsmul {m : ℤ} (hm : m ≠ 0) :
    ∃ n : ℕ, ∀ c : ℤ, m ≠ (2 ^ n) • c := by
  refine ⟨m.natAbs, fun c hc => ?_⟩
  rw [nsmul_eq_mul] at hc
  push_cast at hc
  have hlt : (m.natAbs : ℤ) < 2 ^ m.natAbs := by
    have := Nat.lt_two_pow_self (n := m.natAbs)
    exact_mod_cast this
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [mul_zero] at hc
    exact hm hc
  · have habs : |m| = 2 ^ m.natAbs * |c| := by
      conv_lhs => rw [hc]
      rw [abs_mul, abs_pow, abs_two]
    have h1 : (2 : ℤ) ^ m.natAbs ≤ |m| := by
      rw [habs]
      exact le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 2 ^ m.natAbs) (Int.one_le_abs hc0)
    rw [Int.abs_eq_natAbs] at h1
    exact absurd h1 (not_le.2 hlt)

/-- An element divisible by every power of `2` is killed by every additive hom to `ℤ`. -/
theorem intHom_eq_zero_of_forall_two_pow {R : Type*} [Ring R] (φ : R →+ ℤ) {x : R}
    (h : ∀ n : ℕ, ∃ y : R, x = (2 ^ n) • y) : φ x = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := int_exists_not_two_pow_nsmul hne
  obtain ⟨y, hy⟩ := h n
  exact hn (φ y) (by rw [hy, map_nsmul])

/-- **A ring whose additive group is separated by homomorphisms to `ℤ` has zero socle.**  This is
the packaged form of `socle_eq_bot_of_nsmul_separated` at `k = 2`, and applies verbatim to `Rᵐᵒᵖ`
(same additive group), settling both DART sides at once. -/
theorem socle_eq_bot_of_intHom_separating {R : Type*} [Ring R]
    (h : ∀ b : R, b ≠ 0 → ∃ φ : R →+ ℤ, φ b ≠ 0) : Ring.socle R = ⊥ := by
  refine socle_eq_bot_of_nsmul_separated (k := 2) ?_ ?_
  · intro y hy
    by_contra hy0
    obtain ⟨φ, hφ⟩ := h y hy0
    have h2 : (2 : ℕ) • φ y = 0 := by rw [← map_nsmul, hy, map_zero]
    exact hφ (by simpa using h2)
  · intro b hb
    obtain ⟨φ, hφ⟩ := h b hb
    obtain ⟨n, hn⟩ := int_exists_not_two_pow_nsmul hφ
    exact ⟨n, fun y hy => hn (φ y) (by rw [hy, map_nsmul])⟩

end NsmulSeparated

section Prod

/-- `socle R = ⊥` says exactly that the ideal lattice of `R` has no atoms. -/
theorem not_isAtom_of_socle_eq_bot {R : Type*} [Ring R] (h : Ring.socle R = ⊥) (I : Ideal R) :
    ¬ IsAtom I := by
  intro hI
  refine hI.1 (le_bot_iff.1 ?_)
  rw [← h, socle_eq_sSup_atoms]
  exact le_sSup hI

/-- An atom of a product order is an atom in one coordinate and `⊥` in the other; so a product of
two lattices with no atoms has no atoms. -/
theorem not_isAtom_prod {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (hα : ∀ a : α, ¬ IsAtom a) (hβ : ∀ b : β, ¬ IsAtom b) (p : α × β) : ¬ IsAtom p := by
  intro hp
  have hsplit : p.1 ≠ ⊥ ∨ p.2 ≠ ⊥ := by
    by_contra hc
    push Not at hc
    exact hp.1 (Prod.ext_iff.2 ⟨hc.1, hc.2⟩)
  rcases hsplit with h1 | h2
  · -- first coordinate nonzero: `(p.1, ⊥)` is a nonzero element below `p`, hence equals `p`
    have hle : (p.1, (⊥ : β)) ≤ p := ⟨le_rfl, bot_le⟩
    have hne : (p.1, (⊥ : β)) ≠ ⊥ := by
      intro hc
      exact h1 (congrArg Prod.fst hc)
    have heq : (p.1, (⊥ : β)) = p := (hp.le_iff.1 hle).resolve_left hne
    refine hα p.1 ⟨h1, fun b hb => ?_⟩
    have hlt : ((b, (⊥ : β)) : α × β) < p := by
      rw [← heq]
      exact Prod.mk_lt_mk_iff_left.2 hb
    exact congrArg Prod.fst (hp.2 _ hlt)
  · have hle : (((⊥ : α), p.2) : α × β) ≤ p := ⟨bot_le, le_rfl⟩
    have hne : (((⊥ : α), p.2) : α × β) ≠ ⊥ := by
      intro hc
      exact h2 (congrArg Prod.snd hc)
    have heq : (((⊥ : α), p.2) : α × β) = p := (hp.le_iff.1 hle).resolve_left hne
    refine hβ p.2 ⟨h2, fun b hb => ?_⟩
    have hlt : (((⊥ : α), b) : α × β) < p := by
      rw [← heq]
      exact Prod.mk_lt_mk_iff_right.2 hb
    exact congrArg Prod.snd (hp.2 _ hlt)

/-- **A product of two rings with zero socle has zero socle** — the binary companion of
`socle_eq_bot_of_forall_socle_eq_bot`, via Mathlib's `Ideal.idealProdEquiv`.  DART's "it is the
product of two domains, so has no minimal ideals". -/
theorem socle_prod_eq_bot {R S : Type*} [CommRing R] [CommRing S]
    (hR : Ring.socle R = ⊥) (hS : Ring.socle S = ⊥) : Ring.socle (R × S) = ⊥ := by
  rw [socle_eq_sSup_atoms]
  refine sSup_eq_bot.mpr fun I hI => absurd hI ?_
  intro hatom
  exact not_isAtom_prod (not_isAtom_of_socle_eq_bot hR) (not_isAtom_of_socle_eq_bot hS)
    (Ideal.idealProdEquiv I) ((Ideal.idealProdEquiv.isAtom_iff I).2 hatom)

end Prod

section Pi

variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]

/-- **A product of rings with zero socle has zero socle** — no finiteness on `ι`, since
`PiSocle.socle_le_pi` needs none.  This is DART's "product of domains has no minimal ideals". -/
theorem socle_eq_bot_of_forall_socle_eq_bot (h : ∀ i, Ring.socle (R i) = ⊥) :
    Ring.socle (∀ i, R i) = ⊥ := by
  refine le_bot_iff.1 (le_trans PiSocle.socle_le_pi ?_)
  intro x hx
  rw [Ideal.mem_pi] at hx
  have hx0 : ∀ i, x i = 0 := fun i => by
    have hi := hx i
    rw [h i] at hi
    simpa using hi
  simp only [Submodule.mem_bot]
  funext i
  exact hx0 i

end Pi

end DartLean
