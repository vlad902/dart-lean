module

public import DartLean.Slop.EventuallyToeplitz.SterSZeroDivisors

@[expose] public section

namespace DartLean

/-! # Matrices of `R_83` supported on the top row -/

namespace R_83

theorem topRow'_mem_sub {A : Type u} [Ring A] (F : Type*) [Field F] [Algebra F A] (g : ℕ → A) :
    DartLean.SterS.rowMat' g ∈ SterS.sub A F := by
  refine ⟨⟨1, fun i j hi => ?_⟩, ⟨1, fun i j hi => ?_⟩⟩
  · rw [DartLean.SterS.entry_rowMat', DartLean.SterS.entry_rowMat']
    have h1 : i ≠ 0 := by omega
    simp [h1]
  · rw [DartLean.SterS.entry_rowMat']
    have h1 : i ≠ 0 := by omega
    simp [h1]

theorem topRow'_injective {A : Type u} [Ring A] : Function.Injective (fun g : ℕ → A => DartLean.SterS.rowMat' g) := by
  intro g g' h
  funext j
  have := congrFun (congrFun (congrArg SterS.entry h) 0) j
  simpa [DartLean.SterS.entry_rowMat'] using this

end R_83

end DartLean
