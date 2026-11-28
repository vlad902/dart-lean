module

public import DartLean.RingProperties.P_44.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_81.Meta
public import Mathlib.Basic.Countable.Basic

/-! # Countable Kasch rings have invariant basis number

Failure of IBN gives two split copies of a nonzero finite free module inside itself.
In its matrix ring this gives a binary tree of split inclusions. Each branch determines
a proper left ideal and, using a maximal extension, a nonzero vector in a simple module
fixed by all prefix projections. Left Kasch for the matrix ring puts these vectors in the
same regular module, where branches that split must give distinct vectors.

No published source is known.
-/

@[expose] public section

namespace DartLean

open LinearMap

private def branchInclusion {A : Type*} [Monoid A] (x : Bool → A) (α : ℕ → Bool) : ℕ → A
  | 0 => 1
  | n + 1 => branchInclusion x α n * x (α n)

private def branchRetraction {A : Type*} [Monoid A] (y : Bool → A) (α : ℕ → Bool) : ℕ → A
  | 0 => 1
  | n + 1 => y (α n) * branchRetraction y α n

private theorem not_kasch_of_binary_split {A : Type*} [Ring A] [Nontrivial A] [Countable A]
    (x y : Bool → A) (diag : ∀ b, y b * x b = 1)
    (offDiag : ∀ b c, b ≠ c → y b * x c = 0) : ¬ P_81.left A := by
  classical
  intro hKasch
  let X := branchInclusion x
  let Y := branchRetraction y
  have retract (α : ℕ → Bool) (n : ℕ) : Y α n * X α n = 1 := by
    induction n with
    | zero => simp [X, Y, branchInclusion, branchRetraction]
    | succ n ih =>
      change (y (α n) * Y α n) * (X α n * x (α n)) = 1
      rw [mul_assoc, ← mul_assoc (Y α n), ih, one_mul, diag]
  let E (α : ℕ → Bool) (n : ℕ) := X α n * Y α n
  have witness (α : ℕ → Bool) : ∃ a : A, a ≠ 0 ∧ ∀ n, E α n * a = a := by
    -- The left annihilators of the prefix inclusions increase along the branch.
    let K (n : ℕ) := LinearMap.ker (LinearMap.mulRight A (X α n))
    have hK : Monotone K := monotone_nat_of_le_succ fun n a ha => by
      change a * X α n = 0 at ha
      change a * (X α n * x (α n)) = 0
      rw [← mul_assoc, ha, zero_mul]
    let I : Ideal A := ⨆ n, K n
    have hI : I ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed K hK.directed_le).mp h1
      change (1 : A) * X α n = 0 at hn
      rw [one_mul] at hn
      exact (one_ne_zero : (1 : A) ≠ 0) (by simpa [hn] using (retract α n).symm)
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨L, _, ⟨g⟩⟩ := P81.reduce.mp hKasch J hJ
    let f := L.subtype.comp (g.toLinearMap.comp J.mkQ)
    have hf : f (1 : A) ≠ 0 := by
      intro h
      have hq : J.mkQ (1 : A) = 0 := by
        apply g.injective
        apply Subtype.ext
        simpa [f] using h
      exact hJ.ne_top ((Ideal.eq_top_iff_one J).mpr ((Submodule.Quotient.mk_eq_zero J).mp hq))
    refine ⟨f 1, hf, ?_⟩
    intro n
    have hmem : 1 - E α n ∈ J := hIJ ((le_iSup K n) (by
      change (1 - X α n * Y α n) * X α n = 0
      rw [sub_mul, one_mul, mul_assoc, retract, mul_one, sub_self]))
    have hzero : f (1 - E α n) = 0 := by
      have hq : J.mkQ (1 - E α n) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hmem
      simp [f, hq]
    have hmap : f (E α n) = E α n * f 1 := by
      simpa using f.map_smul (E α n) (1 : A)
    rw [map_sub, hmap, sub_eq_zero] at hzero
    exact hzero.symm
  choose a ha hfix using witness
  have hinj : Function.Injective a := by
    intro α β hab
    funext n
    suffices h : ∀ n, X α n = X β n ∧ Y α n = Y β n ∧ α n = β n by
      exact (h n).2.2
    have step (n : ℕ) (hx : X α n = X β n) (hy : Y α n = Y β n) : α n = β n := by
      by_contra hne
      have hOrth : E α (n + 1) * E β (n + 1) = 0 := by
        change ((X α n * x (α n)) * (y (α n) * Y α n)) *
          ((X β n * x (β n)) * (y (β n) * Y β n)) = 0
        rw [← hx, ← hy]
        simp only [mul_assoc]
        rw [← mul_assoc (Y α n), retract, one_mul, ← mul_assoc (y (α n)), offDiag _ _ hne]
        simp
      apply ha α
      calc
        a α = E α (n + 1) * (E β (n + 1) * a α) := by
          rw [hab, hfix β, ← hab, hfix α]
        _ = 0 := by rw [← mul_assoc, hOrth, zero_mul]
    intro n
    induction n with
    | zero =>
      exact ⟨rfl, rfl, step 0 rfl rfl⟩
    | succ n ih =>
      obtain ⟨hx, hy, hbit⟩ := ih
      have hx' : X α (n + 1) = X β (n + 1) := by
        change X α n * x (α n) = X β n * x (β n)
        rw [hx, hbit]
      have hy' : Y α (n + 1) = Y β (n + 1) := by
        change y (α n) * Y α n = y (β n) * Y β n
        rw [hy, hbit]
      exact ⟨hx', hy', step (n + 1) hx' hy'⟩
  obtain ⟨s, hs⟩ := countable_iff_exists_surjective.mp hinj.countable
  obtain ⟨n, hn⟩ := hs (fun n => !(s n n))
  exact Bool.not_ne_self _ (congrFun hn n).symm

private def splitFree (R : Type*) [Ring R] (n k : ℕ) :
    (Fin (n + k) → R) ≃ₗ[R] (Fin n → R) × (Fin k → R) :=
  (LinearEquiv.piCongrLeft R (fun _ => R) finSumFinEquiv.symm).trans
    (LinearEquiv.sumPiEquivProdPi R _ _ (fun _ => R))

private theorem not_kasch_of_unequal_free {R : Type*} [Ring R] [Nontrivial R] [Countable R]
    {n m : ℕ} (hnm : n < m) (e : (Fin n → R) ≃ₗ[R] (Fin m → R)) : ¬ P_81.left R := by
  classical
  intro h
  have hn : 0 < n := by
    by_contra! hn
    have : IsEmpty (Fin n) := Fin.isEmpty_iff.mpr (by omega)
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hs : Subsingleton (Fin m → R) := e.toEquiv.symm.injective.subsingleton
    exact not_subsingleton (Fin m → R) hs
  let d := m - n
  have hd : 0 < d := by dsimp [d]; omega
  have hm : m = n + d := by dsimp [d]; omega
  have grow (k : ℕ) :
      (Fin (n + k * d) → R) ≃ₗ[R] (Fin (n + (k + 1) * d) → R) :=
    (splitFree R n (k * d)).trans
      ((e.prodCongr (LinearEquiv.refl R (Fin (k * d) → R))).trans
      ((splitFree R m (k * d)).symm.trans
      (LinearEquiv.piCongrLeft R (fun _ => R)
        (finCongr (by rw [hm, Nat.add_mul]; omega)))))
  have expand (k : ℕ) : Nonempty ((Fin n → R) ≃ₗ[R] (Fin (n + k * d) → R)) := by
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact ⟨LinearEquiv.refl R _⟩
    | succ k ih =>
      obtain ⟨f⟩ := ih
      exact ⟨f.trans (grow k)⟩
  obtain ⟨f⟩ := expand n
  let k := n * d - n
  have hk : n + k = n * d := by
    dsimp [k]
    exact Nat.add_sub_of_le (Nat.le_mul_of_pos_right n hd)
  let V := Fin n → R
  let F : V ≃ₗ[R] V × (V × (Fin k → R)) :=
    f.trans ((LinearEquiv.piCongrLeft R (fun _ => R) (finCongr (by rw [hk]))).trans
      ((splitFree R n (n + k)).trans
        ((LinearEquiv.refl R V).prodCongr (splitFree R n k))))
  let p (b : Bool) : V →ₗ[R] V :=
    (if b then (LinearMap.fst R V (Fin k → R)).comp
      (LinearMap.snd R V (V × (Fin k → R)))
    else LinearMap.fst R V (V × (Fin k → R))).comp F.toLinearMap
  let i (b : Bool) : V →ₗ[R] V :=
    F.symm.toLinearMap.comp
      (if b then (LinearMap.inr R V (V × (Fin k → R))).comp (LinearMap.inl R V (Fin k → R))
      else LinearMap.inl R V (V × (Fin k → R)))
  have hpi (b c : Bool) : (p c).comp (i b) = if b = c then LinearMap.id else 0 := by
    apply LinearMap.ext
    intro v
    cases b <;> cases c <;> simp [p, i]
  let A := Matrix (Fin n) (Fin n) R
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Countable A := (inferInstance : Countable (Fin n → Fin n → R))
  let x (b : Bool) : A := (p b).toMatrixRight'
  let y (b : Bool) : A := (i b).toMatrixRight'
  -- Matrices act on rows on the right, so their multiplication reverses composition.
  apply not_kasch_of_binary_split x y ?_ ?_ (MP_2_P_81 n hn h)
  · intro b
    change (i b).toMatrixRight' * (p b).toMatrixRight' = 1
    rw [← LinearMap.toMatrixRight'_comp, hpi, ite_eq_left rfl, LinearMap.toMatrixRight'_id]
  · intro b c hbc
    change (i b).toMatrixRight' * (p c).toMatrixRight' = 0
    rw [← LinearMap.toMatrixRight'_comp, hpi, ite_eq_right hbc, map_zero]

/-- A countable left Kasch ring has invariant basis number. -/
@[dart_ring_theorem]
theorem T_101460 {R : Type*} [Ring R] [Nontrivial R] :
    P_81.left R ∧ P_149 R → P_44 R := by
  intro ⟨hK, hC⟩
  have : Countable R := hC
  refine ⟨fun {n m} e => ?_⟩
  rcases lt_trichotomy n m with h | h | h
  · exact (not_kasch_of_unequal_free h e hK).elim
  · exact h
  · exact (not_kasch_of_unequal_free h e.symm hK).elim

/-- A countable right Kasch ring has invariant basis number. -/
theorem T_101460_right {R : Type*} [Ring R] [Nontrivial R] :
    P_81.right R ∧ P_149 R → P_44 R := fun ⟨hK, hC⟩ =>
  MulOpposite.invariantBasisNumber_iff.mp
    (T_101460 ⟨hK, (P_149.symmetric_iff' R).mp hC⟩)

end DartLean
