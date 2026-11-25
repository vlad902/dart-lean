module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.RingTheorems.T_120
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.WellFounded

@[expose] public section

universe u

namespace DartLean

/-! # DCC on left annihilators from layer data

An abstract chain-condition engine (left-handed in the module variable, right-handed in the
conclusion: DCC on **left** annihilators, i.e. ACC on right annihilators, `P_89.right`).

**Setting.**  `I : ℕ → Ideal R` is an antitone chain of left ideals with `I h = ⊥`, and `S ⊆ R`
is a set containing `1` such that

* (i) every `c ∈ S` is left cancellable: `c * z = 0 → z = 0`;
* (ii) `c * I i = I i` for every `c ∈ S` and `i ≥ 1`.

For a left annihilator `H = l(X)` put

* `layer I i H = (H ⊓ I i) ⊔ I (i + 1)`, the image of `H ∩ I i` in the layer `I i / I (i + 1)`;
* `sat S (I 1) H = {u | ∃ c ∈ S, ∃ a ∈ H, c u - a ∈ I 1}`, the level-0 saturation.

By (i) and (ii) every `layer I i H` (`i ≥ 1`) is **`S`-divisible** (`IsDivLayer`): `c z` in it
with `z ∈ I i` forces `z` in it (`layer_isDivLayer`).  If `H' ≤ H` are left annihilators with
equal layers for `1 ≤ i < h` and equal saturations, then `H = H'`: a descending induction gives
`H ⊓ I 1 = H' ⊓ I 1` (`inf_eq_inf_of_layer_eq`), and for `u ∈ H` a witness `c u - a ∈ I 1` with
`a ∈ H'` puts `c u` in `H'`, hence `u ∈ H'` by (i) (`le_of_layer_eq_of_sat_eq`).

**Theorem** (`P_90_left_of_layers`, `P_89_right_of_layers`).  If moreover the `S`-divisible layer
ideals satisfy DCC for each `1 ≤ i < h` and the saturations of left annihilators satisfy DCC, then
`R` has DCC on left annihilators, equivalently ACC on right annihilators.

In applications `I i = Pⁱ` for a nilpotent ideal `P`, the `S`-divisible layer ideals are the
subspaces of the layer `Pⁱ / Pⁱ⁺¹` over the left quotient ring `Q = S̄⁻¹(R / P)`, and the
saturations correspond to the left ideals `Q · H̄` of `Q`; finite `Q`-length of `Q` and of the
layers gives both DCC hypotheses.  The proof here is a componentwise chain-condition argument,
so no lengths or Ore localizations appear.
-/

namespace LayerAnnihilatorDCC

variable {R : Type u} [Ring R]

/-- `H` is the left annihilator of some subset. -/
def IsLeftAnn (H : Ideal R) : Prop := ∃ X : Set R, H = leftAnnihilator X

/-- The image of `H ∩ I i` in the layer `I i / I (i + 1)`, as the left ideal
`(H ⊓ I i) ⊔ I (i + 1)`. -/
def layer (I : ℕ → Ideal R) (i : ℕ) (H : Ideal R) : Ideal R := (H ⊓ I i) ⊔ I (i + 1)

/-- The level-0 saturation `{u | ∃ c ∈ S, ∃ a ∈ H, c u - a ∈ I₁}`. -/
def sat (S : Set R) (I₁ : Ideal R) (H : Ideal R) : Set R :=
  {u | ∃ c ∈ S, ∃ a ∈ H, c * u - a ∈ I₁}

/-- An `S`-divisible left ideal of the layer `I i / I (i + 1)`. -/
def IsDivLayer (S : Set R) (I : ℕ → Ideal R) (i : ℕ) (V : Ideal R) : Prop :=
  I (i + 1) ≤ V ∧ V ≤ I i ∧ ∀ c ∈ S, ∀ z ∈ I i, c * z ∈ V → z ∈ V

theorem layer_mono (I : ℕ → Ideal R) (i : ℕ) {H H' : Ideal R} (h : H' ≤ H) :
    layer I i H' ≤ layer I i H :=
  sup_le_sup_right (inf_le_inf_right _ h) _

theorem sat_mono (S : Set R) (I₁ : Ideal R) {H H' : Ideal R} (h : H' ≤ H) :
    sat S I₁ H' ⊆ sat S I₁ H := fun _ ⟨c, hc, a, ha, hu⟩ => ⟨c, hc, a, h ha, hu⟩

theorem le_sat {S : Set R} (hS1 : (1 : R) ∈ S) (I₁ : Ideal R) (H : Ideal R) :
    (H : Set R) ⊆ sat S I₁ H := fun u hu => ⟨1, hS1, u, hu, by simp⟩

variable {S : Set R} (hcan : ∀ c ∈ S, ∀ z : R, c * z = 0 → z = 0)
include hcan

/-- A left annihilator is closed under cancelling a left factor from `S`. -/
theorem mem_of_mul_mem {H : Ideal R} (hH : IsLeftAnn H) {c : R} (hc : c ∈ S) {u : R}
    (hu : c * u ∈ H) : u ∈ H := by
  obtain ⟨X, rfl⟩ := hH
  intro x hx
  exact hcan c hc _ (by rw [← mul_assoc]; exact hu x hx)

variable {I : ℕ → Ideal R}
  (hdiv : ∀ i, 1 ≤ i → ∀ c ∈ S, ∀ x ∈ I i, ∃ z ∈ I i, c * z = x)

include hdiv in
/-- **Step 1.**  The layers of a left annihilator are `S`-divisible. -/
theorem layer_isDivLayer (hI : Antitone I) {i : ℕ} (hi : 1 ≤ i) {H : Ideal R}
    (hH : IsLeftAnn H) : IsDivLayer S I i (layer I i H) := by
  refine ⟨le_sup_right, sup_le inf_le_right (hI (Nat.le_succ i)), fun c hc z hz hcz => ?_⟩
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hcz
  obtain ⟨u', hu', rfl⟩ := hdiv i hi c hc u hu.2
  obtain ⟨w', hw', rfl⟩ := hdiv (i + 1) (by omega) c hc w hw
  have hz' : z = u' + w' := by
    rw [← sub_eq_zero]
    apply hcan c hc
    rw [mul_sub, mul_add, huw, sub_self]
  rw [hz']
  exact Submodule.add_mem_sup ⟨mem_of_mul_mem hcan hH hc hu.1, hu'⟩ hw'

omit hcan in
/-- **Step 3(a).**  Equal layers for `1 ≤ i < h` force `H ⊓ I i = H' ⊓ I i` for all `i ≥ 1`. -/
theorem inf_eq_inf_of_layer_eq (hI : Antitone I) {h : ℕ} (hh : I h = ⊥) {H H' : Ideal R}
    (hle : H' ≤ H) (hlay : ∀ i, 1 ≤ i → i < h → layer I i H = layer I i H') :
    ∀ i, 1 ≤ i → H ⊓ I i = H' ⊓ I i := by
  -- descending induction on `i`, written as induction on `h - i`
  suffices ∀ k i, h - i = k → 1 ≤ i → H ⊓ I i = H' ⊓ I i from fun i hi => this _ i rfl hi
  intro k
  induction k with
  | zero =>
    intro i hk _
    have : I i = ⊥ := eq_bot_iff.mpr (hh ▸ hI (by omega))
    rw [this, inf_bot_eq, inf_bot_eq]
  | succ k ih =>
    intro i hk hi
    have hih := ih (i + 1) (by omega) (by omega)
    refine le_antisymm (fun u hu => ⟨?_, hu.2⟩) (inf_le_inf_right _ hle)
    have hul : u ∈ layer I i H' := hlay i hi (by omega) ▸ Submodule.mem_sup_left hu
    obtain ⟨u', hu', w, hw, hsum⟩ := Submodule.mem_sup.mp hul
    have hwH : w ∈ H ⊓ I (i + 1) :=
      ⟨by rw [← sub_eq_of_eq_add' hsum.symm]; exact H.sub_mem hu.1 (hle hu'.1), hw⟩
    rw [hih] at hwH
    rw [← hsum]
    exact H'.add_mem hu'.1 hwH.1

/-- **Step 3(b).**  Nested left annihilators with equal layers and equal saturations coincide. -/
theorem le_of_layer_eq_of_sat_eq (hS1 : (1 : R) ∈ S) (hI : Antitone I) {h : ℕ} (hh : I h = ⊥)
    {H H' : Ideal R} (hH' : IsLeftAnn H') (hle : H' ≤ H)
    (hlay : ∀ i, 1 ≤ i → i < h → layer I i H = layer I i H')
    (hsat : sat S (I 1) H = sat S (I 1) H') : H ≤ H' := by
  intro u hu
  have hu' : u ∈ sat S (I 1) H' := hsat ▸ le_sat hS1 _ H hu
  obtain ⟨c, hc, a, ha, hca⟩ := hu'
  have h1 : c * u - a ∈ H ⊓ I 1 := ⟨H.sub_mem (H.mul_mem_left c hu) (hle ha), hca⟩
  rw [inf_eq_inf_of_layer_eq hI hh hle hlay 1 le_rfl] at h1
  refine mem_of_mul_mem hcan hH' hc ?_
  have := H'.add_mem h1.1 ha
  rwa [sub_add_cancel] at this

include hdiv in
/-- **DCC form.**  Under (i), (ii), DCC on the `S`-divisible layer ideals for
`1 ≤ i < h`, and DCC on the saturations of left annihilators, `R` has DCC on left
annihilators. -/
theorem P_90_left_of_layers (hS1 : (1 : R) ∈ S) (hI : Antitone I) {h : ℕ} (hh : I h = ⊥)
    (hlayer : ∀ i, 1 ≤ i → i < h → WellFoundedLT {V : Ideal R // IsDivLayer S I i V})
    (hsat : WellFoundedLT {T : Set R // ∃ H : Ideal R, IsLeftAnn H ∧ T = sat S (I 1) H}) :
    P_90.left R := by
  intro f hann hmono
  choose X hX using hann
  let H : ℕ → Ideal R := fun n => leftAnnihilator (X n)
  have hHf : ∀ n, (H n : Set R) = f n := fun n => (hX n).symm
  have hHL : ∀ n, IsLeftAnn (H n) := fun n => ⟨X n, rfl⟩
  have hHanti : Antitone H := by
    refine antitone_nat_of_succ_le fun n x hx => ?_
    have hx' : x ∈ f (n + 1) := by rw [← hHf]; exact hx
    have := hmono n hx'
    rw [← hHf] at this
    exact this
  -- each layer stabilizes
  have hlayN : ∀ i, ∃ N, 1 ≤ i → i < h → ∀ m, N ≤ m → layer I i (H N) = layer I i (H m) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i < h
    · have := hlayer i hi.1 hi.2
      let g : ℕ → {V : Ideal R // IsDivLayer S I i V} := fun n =>
        ⟨layer I i (H n), layer_isDivLayer hcan hdiv hI hi.1 (hHL n)⟩
      obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition (f := g)
        (fun a b hab => layer_mono I i (hHanti hab))
      exact ⟨N, fun _ _ m hm => congrArg Subtype.val (hN m hm)⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Nl hNl using hlayN
  -- the saturation stabilizes
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ m, N₀ ≤ m → sat S (I 1) (H N₀) = sat S (I 1) (H m) := by
    let g : ℕ → {T : Set R // ∃ H : Ideal R, IsLeftAnn H ∧ T = sat S (I 1) H} := fun n =>
      ⟨sat S (I 1) (H n), H n, hHL n, rfl⟩
    obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition (f := g)
      (fun a b hab => sat_mono S (I 1) (hHanti hab))
    exact ⟨N, fun m hm => congrArg Subtype.val (hN m hm)⟩
  let N := N₀ + (Finset.range h).sum Nl
  have hNi : ∀ i, i < h → Nl i ≤ N := fun i hi =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans
      (Nat.le_add_left _ _)
  refine ⟨N, ?_⟩
  have hle : H (N + 1) ≤ H N := hHanti (Nat.le_succ N)
  have key : H N ≤ H (N + 1) := by
    refine le_of_layer_eq_of_sat_eq hcan hS1 hI hh (hHL _) hle (fun i h1 h2 => ?_) ?_
    · rw [← hNl i h1 h2 N (hNi i h2), ← hNl i h1 h2 (N + 1) ((hNi i h2).trans (Nat.le_succ N))]
    · rw [← hN₀ N (Nat.le_add_right _ _), ← hN₀ (N + 1) ((Nat.le_add_right _ _).trans
        (Nat.le_succ N))]
  intro x hx
  rw [← hHf] at hx ⊢
  exact key hx

include hdiv in
/-- **ACC form**: the conclusion of `P_90_left_of_layers` is ACC on right
annihilators, DaRT's `P_89` on the right (`T_120`). -/
theorem P_89_right_of_layers (hS1 : (1 : R) ∈ S) (hI : Antitone I) {h : ℕ} (hh : I h = ⊥)
    (hlayer : ∀ i, 1 ≤ i → i < h → WellFoundedLT {V : Ideal R // IsDivLayer S I i V})
    (hsat : WellFoundedLT {T : Set R // ∃ H : Ideal R, IsLeftAnn H ∧ T = sat S (I 1) H}) :
    P_89.right R :=
  T_120.mpr (P_90_left_of_layers hcan hdiv hS1 hI hh hlayer hsat)

end LayerAnnihilatorDCC

end DartLean
