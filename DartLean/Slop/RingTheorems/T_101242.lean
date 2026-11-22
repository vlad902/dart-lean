module

public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Injectivity.SimpleInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_101242` — orthogonally finite ∧ nonsingular (L) ∧ simple-injective (L) ⟹ f.g. socle (L)

**Source.**  None: this project's own proof.

**Proof.**  Suppose the left socle is not finitely generated.

1. *Infinitely many independent minimal left ideals.*  A finite sum `F` of minimal left ideals is
   finitely generated and lies in the socle, so it is not the whole socle; hence some minimal left
   ideal `W ⊄ F`, and `W ∩ F = 0` because `W` is an atom.  Recursion gives an independent family
   `W₀, W₁, …` of minimal left ideals (`exists_iSupIndep_atoms`).
2. *Idempotents.*  For each `n` let `Kₙ = ∑_{m ≠ n} Wₘ` and choose `Cₙ ⊇ Kₙ` maximal with
   `Wₙ ∩ Cₙ = 0`, so `Wₙ ⊕ Cₙ` is essential.  The projection `Wₙ ⊕ Cₙ → R` onto `Wₙ` has simple
   image `Wₙ`, so simple-injectivity realizes it as right multiplication by some `cₙ`
   (`exists_mul_eq_proj`): `w cₙ = w` on `Wₙ`, `x cₙ = 0` on `Cₙ`.
3. `Wₙ ⊕ Cₙ` left-annihilates `cₙ² − cₙ`, and for `m ≠ n` (where `Wₙ ≤ Kₘ ≤ Cₘ`) it
   left-annihilates `cₙ cₘ`.  Left nonsingularity makes both zero, and `cₙ ≠ 0` as `Wₙ ≠ 0`.
   So the `cₙ` are infinitely many nonzero orthogonal idempotents, contradicting orthogonal
   finiteness.

One essential left ideal per minimal left ideal makes the lifted projections orthogonal at once.

Only left nonsingularity is used for the two elements `cₙ² − cₙ` and `cₙ cₘ`; the right version
is the mirror on `Rᵐᵒᵖ`. -/

namespace FGSocleSI

variable {R : Type u} [Ring R]

/-- An atom of the ideal lattice is principal, hence finitely generated. -/
theorem fg_of_isAtom {W : Ideal R} (hW : IsAtom W) : W.FG := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  have hle : Ideal.span {w} ≤ W := (Ideal.span_singleton_le_iff_mem _).mpr hw
  rcases hW.le_iff.mp hle with h | h
  · exact absurd (Ideal.span_singleton_eq_bot.mp h) hw0
  · exact h ▸ ⟨{w}, by simp⟩

/-- If the left socle is not finitely generated, every finitely generated left ideal inside it
misses some minimal left ideal. -/
theorem exists_atom_not_le (hfg : ¬ (Ring.socle R).FG) {F : Ideal R} (hF : F.FG)
    (hFs : F ≤ Ring.socle R) : ∃ W : Ideal R, IsAtom W ∧ ¬ W ≤ F := by
  by_contra h
  push Not at h
  apply hfg
  have : Ring.socle R ≤ F := by
    rw [socle_eq_sSup_atoms]
    exact sSup_le fun W hW => h W hW
  exact (le_antisymm this hFs) ▸ hF

/-- An atom not below `F` is disjoint from `F`. -/
theorem disjoint_of_isAtom_of_not_le {W F : Ideal R} (hW : IsAtom W) (hWF : ¬ W ≤ F) :
    Disjoint W F := by
  rw [disjoint_iff]
  rcases hW.le_iff.mp (inf_le_left : W ⊓ F ≤ W) with h | h
  · exact h
  · exact absurd (h ▸ inf_le_right) hWF

/-- A non-finitely-generated left socle contains an independent `ℕ`-family of minimal left
ideals. -/
theorem exists_iSupIndep_atoms (hfg : ¬ (Ring.socle R).FG) :
    ∃ W : ℕ → Ideal R, iSupIndep W ∧ ∀ n, IsAtom (W n) := by
  classical
  -- `g F` is a minimal left ideal not below `F`, when one exists.
  let g : Ideal R → Ideal R := fun F =>
    if h : ∃ W : Ideal R, IsAtom W ∧ ¬ W ≤ F then h.choose else ⊥
  let S : ℕ → Ideal R := fun n => Nat.rec ⊥ (fun _ F => F ⊔ g F) n
  have hS0 : S 0 = ⊥ := rfl
  have hSs : ∀ n, S (n + 1) = S n ⊔ g (S n) := fun _ => rfl
  -- invariant: `S n` is f.g. and inside the socle, so `g (S n)` is a genuine new atom
  have key : ∀ n, (S n).FG ∧ S n ≤ Ring.socle R := by
    intro n
    induction n with
    | zero => exact ⟨hS0 ▸ Submodule.fg_bot, hS0 ▸ bot_le⟩
    | succ n ih =>
      obtain ⟨W, hW, hWn⟩ := exists_atom_not_le hfg ih.1 ih.2
      have hex : ∃ W : Ideal R, IsAtom W ∧ ¬ W ≤ S n := ⟨W, hW, hWn⟩
      have hg : g (S n) = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
      rw [hSs, hg]
      refine ⟨Submodule.FG.sup ih.1 (fg_of_isAtom hex.choose_spec.1), sup_le ih.2 ?_⟩
      rw [socle_eq_sSup_atoms]
      exact le_sSup hex.choose_spec.1
  have hatom : ∀ n, IsAtom (g (S n)) ∧ ¬ g (S n) ≤ S n := by
    intro n
    obtain ⟨W, hW, hWn⟩ := exists_atom_not_le hfg (key n).1 (key n).2
    have hex : ∃ W : Ideal R, IsAtom W ∧ ¬ W ≤ S n := ⟨W, hW, hWn⟩
    have hg : g (S n) = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
    rw [hg]
    exact hex.choose_spec
  have hrange : ∀ n, (Finset.range n).sup (fun m => g (S m)) = S n := by
    intro n
    induction n with
    | zero => simp [hS0]
    | succ n ih => rw [Finset.range_add_one, Finset.sup_insert, ih, hSs, sup_comm]
  refine ⟨fun n => g (S n), iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_,
    fun n => (hatom n).1⟩
  rw [hrange]
  exact disjoint_of_isAtom_of_not_le (hatom n).1 (hatom n).2

/-- **Simple-injectivity realizes the projection onto a minimal left ideal.**  If `W` is a
minimal left ideal and `C` a left ideal with `W ∩ C = 0`, some `c` acts by right multiplication
as the identity on `W` and as zero on `C`. -/
theorem exists_mul_eq_proj (hsi : P_107.left R) {W C : Ideal R} (hW : IsAtom W)
    (hd : Disjoint W C) :
    ∃ c : R, (∀ w ∈ W, w * c = w) ∧ ∀ x ∈ C, x * c = 0 := by
  set T : Ideal R := W ⊔ C
  set p : Submodule R T := Submodule.comap T.subtype W
  set q : Submodule R T := Submodule.comap T.subtype C
  have hpq : IsCompl p q := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, hx⟩ ⟨hxW, hxC⟩
      have : x ∈ W ⊓ C := ⟨hxW, hxC⟩
      rw [hd.eq_bot, Submodule.mem_bot] at this
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, hx⟩ -
      obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      have hwT : w ∈ T := Submodule.mem_sup_left hw
      have hyT : y ∈ T := Submodule.mem_sup_right hy
      have : (⟨w + y, hx⟩ : T) = ⟨w, hwT⟩ + ⟨y, hyT⟩ := rfl
      rw [this]
      exact Submodule.add_mem_sup (show (⟨w, hwT⟩ : T) ∈ p from hw)
        (show (⟨y, hyT⟩ : T) ∈ q from hy)
  set f : T →ₗ[R] R := T.subtype ∘ₗ Submodule.projection p q hpq
  have hfW : ∀ (w : R) (hw : w ∈ W), f ⟨w, Submodule.mem_sup_left hw⟩ = w := by
    intro w hw
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [Submodule.projection_apply_of_mem_left hpq (show (⟨w, _⟩ : T) ∈ p from hw)]
  have hfC : ∀ (x : R) (hx : x ∈ C), f ⟨x, Submodule.mem_sup_right hx⟩ = 0 := by
    intro x hx
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [Submodule.projection_apply_of_mem_right hpq (show (⟨x, _⟩ : T) ∈ q from hx)]
    rfl
  have hrange : LinearMap.range f = W := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      exact Submodule.projection_apply_mem hpq t
    · intro w hw
      exact ⟨_, hfW w hw⟩
  have hsimple : IsSimpleModule R (LinearMap.range f) := by
    rw [isSimpleModule_iff_isAtom, hrange]
    exact hW
  obtain ⟨c, hc⟩ := (P_107_left_iff R).mp hsi T f hsimple
  refine ⟨c, fun w hw => ?_, fun x hx => ?_⟩
  · rw [← hc w (Submodule.mem_sup_left hw), hfW w hw]
  · rw [← hc x (Submodule.mem_sup_right hx), hfC x hx]

/-- An element left-annihilated by an essential left ideal is zero, in a left nonsingular ring. -/
theorem eq_zero_of_essential (hns : IsLeftNonsingular R) {E : Ideal R} (hE : IsEssential E)
    {z : R} (hz : ∀ t ∈ E, t * z = 0) : z = 0 :=
  hns z (hE.mono fun t ht => (mem_leftAnnihilator_singleton).mpr (hz t ht))

/-- **orthogonally finite ∧ nonsingular (L) ∧ simple-injective (L) ⟹ f.g. socle (L).** -/
theorem fg_socle (h39 : P_39 R) (hsi : P_107.left R) (hns : P_73.left R) :
    (Ring.socle R).FG := by
  classical
  by_contra hfg
  obtain ⟨W, hind, hatom⟩ := exists_iSupIndep_atoms hfg
  -- a complement `C n ⊇ ∑_{m ≠ n} W m` of `W n`, with `W n ⊕ C n` essential
  have hC : ∀ n, ∃ C : Ideal R, (⨆ m, ⨆ (_ : m ≠ n), W m) ≤ C ∧ Disjoint (W n) C ∧
      IsEssential (W n ⊔ C) := by
    intro n
    obtain ⟨C, hKC, hmax⟩ := exists_maximal_disjoint_of_le (hind n)
    exact ⟨C, hKC, hmax.1, isEssential_sup_of_maximal_disjoint hmax⟩
  choose C hKC hWC hess using hC
  have hc : ∀ n, ∃ c : R, (∀ w ∈ W n, w * c = w) ∧ ∀ x ∈ C n, x * c = 0 :=
    fun n => exists_mul_eq_proj hsi (hatom n) (hWC n)
  choose c hcW hcC using hc
  -- `W n ≤ C m` for `m ≠ n`
  have hWle : ∀ n m, n ≠ m → W n ≤ C m := fun n m hnm =>
    le_trans (le_trans (le_iSup₂_of_le n hnm le_rfl) le_rfl) (hKC m)
  -- an element killed on the left by `W n ⊔ C n` is zero
  have hkill : ∀ n (z : R), (∀ w ∈ W n, w * z = 0) → (∀ x ∈ C n, x * z = 0) → z = 0 := by
    intro n z hzW hzC
    refine eq_zero_of_essential hns (hess n) fun t ht => ?_
    obtain ⟨w, hw, x, hx, rfl⟩ := Submodule.mem_sup.mp ht
    rw [add_mul, hzW w hw, hzC x hx, add_zero]
  refine h39 ⟨c, ⟨fun n => ?_, fun n m hnm => ?_⟩, fun n hn => ?_⟩
  · -- idempotent
    have := hkill n (c n * c n - c n)
      (fun w hw => by rw [mul_sub, ← mul_assoc, hcW n w hw, hcW n w hw, sub_self])
      (fun x hx => by rw [mul_sub, ← mul_assoc, hcC n x hx, zero_mul, sub_zero])
    exact sub_eq_zero.mp this
  · -- orthogonal
    exact hkill n (c n * c m)
      (fun w hw => by rw [← mul_assoc, hcW n w hw, hcC m w (hWle n m hnm hw)])
      (fun x hx => by rw [← mul_assoc, hcC n x hx, zero_mul])
  · -- nonzero
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hatom n).1
    exact hw0 (by rw [← hcW n w hw, hn, mul_zero])

end FGSocleSI

variable {R : Type u} [Ring R]

/-- **T_101242**: orthogonally finite ∧ simple-injective (L) ∧ nonsingular (L) ⟹
finitely generated socle (L). -/
@[dart_ring_theorem]
theorem T_101242 : P_39 R ∧ P_107.left R ∧ P_73.left R → P_99.left R :=
  fun ⟨h39, h107, h73⟩ => FGSocleSI.fg_socle h39 h107 h73

/-- Mirror of **T_101242**: orthogonally finite ∧ simple-injective (R) ∧ nonsingular (R) ⟹
finitely generated socle (R). -/
theorem T_101242_right : P_39 R ∧ P_107.right R ∧ P_73.right R → P_99.right R :=
  fun ⟨h39, h107, h73⟩ =>
    FGSocleSI.fg_socle ((SymmetricRingProperty.symmetric_iff' R P_39).mp h39) h107 h73

end DartLean
