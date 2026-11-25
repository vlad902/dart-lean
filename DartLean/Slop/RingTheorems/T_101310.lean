module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.Injectivity.PInjectiveArtinian
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

namespace DartLean

/-! # Annihilator chain conditions over semiprimary rings

An ascending chain of common kernels stabilizes layer by layer in the source.
After stabilization on the preceding Loewy layer, evaluation of the tail
takes values in a Noetherian target layer. Finitely many evaluations then
detect equality in the chain.
-/

namespace AnnihilatorTransfer

variable {R X M Y : Type*} [Ring R] [AddCommGroup X] [Module R X]
  [AddCommGroup M] [Module R M]

/-- The submodule of elements killed by a two-sided ideal. -/
def killedBy (J : Ideal R) [J.IsTwoSided] : Submodule R X where
  carrier := {x | ∀ a ∈ J, a • x = 0}
  zero_mem' := fun a _ => smul_zero a
  add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
  smul_mem' := fun r x hx a ha => by rw [← mul_smul, hx _ (J.mul_mem_right r ha)]

/-- The common kernel of the tests indexed by a set. -/
def commonKernel (f : Y → X →ₗ[R] M) (V : Set Y) : Submodule R X :=
  ⨅ y : V, LinearMap.ker (f y)

@[simp] theorem mem_commonKernel (f : Y → X →ₗ[R] M) (V : Set Y) (x : X) :
    x ∈ commonKernel f V ↔ ∀ y ∈ V, f y x = 0 := by
  simp [commonKernel, Subtype.forall]

/-- A nilpotent action on the source and a Noetherian first layer in the target
give ACC on common kernels, provided each common kernel is defined by finitely
many tests from its defining set. -/
theorem stabilizes_commonKernel (J : Ideal R) [J.IsTwoSided] (f : Y → X →ₗ[R] M)
    [IsNoetherian R (killedBy (X := M) J)]
    (hfinite : ∀ V : Set Y, ∃ F : Finset Y, (F : Set Y) ⊆ V ∧
      commonKernel f F = commonKernel f V)
    (V : ℕ → Set Y) (hV : Antitone V) (d : ℕ) (U : Submodule R X)
    (hU : U ≤ killedBy (J ^ d)) :
    ∃ N, ∀ n, N ≤ n → U ⊓ commonKernel f (V N) = U ⊓ commonKernel f (V n) := by
  classical
  let A (U : Submodule R X) (n : ℕ) := U ⊓ commonKernel f (V n)
  have hA (U : Submodule R X) : Monotone (A U) := fun _ _ hij _ hx =>
    ⟨hx.1, (mem_commonKernel ..).2 fun y hy => (mem_commonKernel ..).1 hx.2 y (hV hij hy)⟩
  change ∃ N, ∀ n, N ≤ n → A U N = A U n
  induction d generalizing U with
  | zero =>
    have hu : U = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      have h := hU hx (1 : R) (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      simpa using h
    exact ⟨0, fun n _ => by simp [A, hu]⟩
  | succ d ih =>
    let L : Submodule R X := U ⊓ killedBy (J ^ d)
    obtain ⟨N, hN⟩ := ih L inf_le_right
    obtain ⟨F, hF, hker⟩ := hfinite (V N)
    let W : Submodule R X := ⨅ y : F, (killedBy (X := M) J).comap (f y)
    have hW (n : ℕ) (hn : N ≤ n) : A U n ≤ W := by
      intro x hx
      simp only [W, Submodule.mem_iInf, Submodule.mem_comap]
      intro y j hj
      have hjx : j • x ∈ A L n := by
        refine ⟨⟨U.smul_mem _ hx.1, ?_⟩, (commonKernel f (V n)).smul_mem _ hx.2⟩
        intro a ha
        rw [← mul_smul]
        apply hU hx.1
        rw [show J ^ (d + 1) = J ^ d * J by rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]]
        exact Ideal.mul_mem_mul ha hj
      rw [← hN n hn] at hjx
      rw [← map_smul]
      exact (mem_commonKernel ..).1 hjx.2 y (hF y.property)
    let g : W →ₗ[R] (F → killedBy (X := M) J) := LinearMap.pi fun y =>
      ((f y).comp W.subtype).codRestrict _ fun x =>
        (Submodule.mem_iInf _).mp x.property y
    let B (k : ℕ) : Submodule R W := (A U (N + k)).comap W.subtype
    let C : ℕ →o Submodule R (F → killedBy (X := M) J) :=
      ⟨fun k => (B k).map g, fun i j hij =>
        Submodule.map_mono (Submodule.comap_mono (hA U (Nat.add_le_add_left hij N)))⟩
    obtain ⟨k, hk⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) C
    refine ⟨N + k, fun n hn => le_antisymm (hA U hn) ?_⟩
    intro x hx
    let xW : W := ⟨x, hW n ((Nat.le_add_right N k).trans hn) hx⟩
    have hn' : N + (n - N) = n := Nat.add_sub_of_le ((Nat.le_add_right N k).trans hn)
    have hxB : xW ∈ B (n - N) := by change x ∈ A U (N + (n - N)); rwa [hn']
    have he : g xW ∈ C k := hk (n - N) (by omega) ▸ Submodule.mem_map_of_mem hxB
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp he
    have hz' : (z : X) ∈ A U (N + k) := hz
    have hd : x - (z : X) ∈ commonKernel f (V N) := by
      rw [← hker]
      apply (mem_commonKernel ..).2
      intro y hy
      have heq := congrArg (fun w : F → killedBy (X := M) J => (w ⟨y, hy⟩ : M)) hzx
      change f y (z : X) = f y x at heq
      exact (map_sub (f y) _ _).trans (sub_eq_zero.mpr heq.symm)
    have hd' : x - (z : X) ∈ A U N := ⟨U.sub_mem hx.1 hz'.1, hd⟩
    have hsum := (A U (N + k)).add_mem (hA U (Nat.le_add_right N k) hd') hz'
    simpa using hsum

variable {R : Type*} [Ring R]

/-- Double annihilation fixes left annihilators. -/
theorem leftAnnihilator_rightAnnihilator_leftAnnihilator (V : Set R) :
    leftAnnihilator (rightAnnihilator (leftAnnihilator V : Set R) : Set R) =
      leftAnnihilator V :=
  le_antisymm (leftAnnihilator_antitone (subset_rightAnnihilator_leftAnnihilator V))
    (subset_leftAnnihilator_rightAnnihilator _)

/-- ACC on right annihilators gives finite defining tests for left annihilators. -/
theorem exists_finset_leftAnnihilator_eq (h : P_89.right R) (V : Set R) :
    ∃ F : Finset R, (F : Set R) ⊆ V ∧ leftAnnihilator (F : Set R) = leftAnnihilator V := by
  classical
  obtain ⟨G, hG, he⟩ := exists_finset_rightAnnihilator_eq h (MulOpposite.op '' V)
  let F := G.map MulOpposite.opEquiv.symm.toEmbedding
  have hFG : MulOpposite.op '' (F : Set R) = G := by
    rw [Finset.coe_map, Set.image_image]
    simp
  refine ⟨F, fun x hx => ?_, ?_⟩
  · have hxG : MulOpposite.op x ∈ (G : Set Rᵐᵒᵖ) := by
      rw [← hFG]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hG hxG
    exact MulOpposite.op_injective hxy ▸ hy
  have hop (T : Set R) (x : R) :
      MulOpposite.op x ∈ rightAnnihilator (MulOpposite.op '' T) ↔ x ∈ leftAnnihilator T := by
    simp [← MulOpposite.op_mul]
  ext x
  rw [← hop, ← hop, hFG, he]

end AnnihilatorTransfer

open AnnihilatorTransfer

/-- Over a semiprimary ring with finitely generated left socle, ACC on right
annihilators implies ACC on left annihilators. The finite socle hypothesis
suffices in place of finite left uniform dimension, since the argument only
uses the first Loewy layer in the target. No exact published statement was
identified. -/
@[dart_ring_theorem]
theorem T_101310 {R : Type*} [Ring R] :
    P_20 R ∧ P_99.left R ∧ P_89.right R → P_89.left R := by
  rintro ⟨hprimary, hfg, hacc⟩
  let : IsSemiprimaryRing R := hprimary
  let J := Ring.jacobson R
  have hsoc : killedBy (X := R) J = Ring.socle R := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson]
    rfl
  have : IsNoetherian R (killedBy (X := R) J) := by
    rw [hsoc]
    let : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr hfg
    infer_instance
  let f : R → R →ₗ[R] R := LinearMap.mulRight R
  have hK (V : Set R) : commonKernel f V = leftAnnihilator V := by
    ext x
    simp [f]
  have hF (V : Set R) : ∃ F : Finset R, (F : Set R) ⊆ V ∧
      commonKernel f F = commonKernel f V := by
    simpa only [hK] using exists_finset_leftAnnihilator_eq hacc V
  obtain ⟨d, hd⟩ := hprimary.isNilpotent
  have htop : (⊤ : Submodule R R) ≤ killedBy (J ^ d) := by
    intro x _ a ha
    have hz : a = 0 := by simpa [J, hd, Submodule.zero_eq_bot] using ha
    simp [hz]
  intro A hann hstep
  choose S hS using hann
  let V (n : ℕ) := (rightAnnihilator (A n) : Set R)
  have hV : Antitone V := fun _ _ hij =>
    rightAnnihilator_antitone (monotone_nat_of_le_succ hstep hij)
  obtain ⟨N, hN⟩ := stabilizes_commonKernel J f hF V hV d ⊤ htop
  have hAV (n : ℕ) : (leftAnnihilator (V n) : Set R) = A n := by
    change (leftAnnihilator (rightAnnihilator (A n) : Set R) : Set R) = A n
    rw [hS n]
    change (leftAnnihilator (rightAnnihilator (leftAnnihilator (S n) : Set R) : Set R) : Set R) =
      (leftAnnihilator (S n) : Set R)
    rw [leftAnnihilator_rightAnnihilator_leftAnnihilator]
  have he := hN (N + 1) (Nat.le_succ N)
  simp only [top_inf_eq, hK] at he
  exact ⟨N, by rw [← hAV N, ← hAV (N + 1), he]⟩

/-- The right-handed form, obtained by passage to the opposite ring. -/
theorem T_101310_mirror {R : Type*} [Ring R] :
    P_20 R ∧ P_99.right R ∧ P_89.left R → P_89.right R := by
  simpa only [← RingProperty.right_iff_left_op R, ← RingProperty.left_iff_right_op R,
    ← SymmetricRingProperty.symmetric_iff' R P_20] using (T_101310 (R := Rᵐᵒᵖ))

end DartLean
