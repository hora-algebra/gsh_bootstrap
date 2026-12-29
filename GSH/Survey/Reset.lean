module

public import GSH.Survey.Signed

@[expose] public section

/-! Prefix determination even when the queried provisional
position is negative. A single later reset suffices. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Mix.Tiles GSH.Sites
variable {o o' : Int} {X : Tiling s} {W W' : Timeline T R s C L Y}

theorem settled (chosen : W.chart.signal z)
    (read : ∀ i, i≤z → (W.chart.signal i ↔ W'.chart.signal i)) (early : x+s.R ≤ z) :
    X.grid o W.marks x = X.grid o' W'.marks x := by
  have same : ∀ y : Int, y≤z → (y ∈ W.marks ↔ y ∈ W'.marks) := by
    intro y hy
    constructor
    · intro hit
      obtain ⟨i,rfl,seen⟩ := W.natural hit
      exact (W'.marked i).mpr ((read i (by omega)).mp seen)
    · intro hit
      obtain ⟨i,rfl,seen⟩ := W'.natural hit
      exact (W.marked i).mpr ((read i (by omega)).mpr seen)
  obtain ⟨u,r,r',l,a⟩ := Ordered.common W.sorted W'.sorted ((W.marked _).mpr chosen) same
  have gap : ∀ y, y∈u → y+(s.g:Int)≤z := by
    intro y mem
    have sort := W.sorted
    rw [l] at sort
    exact W.spaced (by rw [l];exact List.mem_append_left _ mem)
      ((W.marked _).mpr chosen) (Ordered.before sort mem)
  rw [l,a]
  have := X.short
  have := X.nonnegative
  have := s.large
  exact X.program.fixed (fun y mem => by have := gap _ mem; omega) (by omega)

structure Lit (F : Almanac T R s C L Y) (t : Tape A M Y g.d) (x j : Nat) : Prop where
  signal : ∃ z, (F.chart t).signal z ∧ z+s.R≤j ∧ settledTo s x z

variable (h : F.SmoothCommon S t u i)
include h

theorem stable (v : Lit F t r ((F.line t).next i)) (near : x≤r+100000000*(s.R:Int)) :
    bare F t x=bare F u x := by
  obtain ⟨z,chosen,early,y⟩ := v.signal
  unfold settledTo at y
  have := h.past.lengths
  have same : F.grid t x=F.grid u x :=
    settled (X:=F.P) (o:=F.o t) (o':=F.o u)
      (W:=F.actual t h.ok.1) (W':=F.actual u h.wf) chosen
      (fun j lo => h.history.signal j (by omega)) (by omega)
  rw [bare,bare,ite_eq_left (by unfold headAt;omega),ite_eq_left (by unfold headAt;omega),top,top,same]

theorem here : Lit F t i ((F.line t).next i) := by
  let W := F.actual t h.ok.1
  obtain ⟨z,g₀,left,right⟩ :=
    W.ends.witness W.signals ((W.site _).mp h.entry) h.ok.2.2.2.1
  have := h.metric
  have := F.space.large
  refine ⟨z,g₀,?_,?_⟩ <;> unfold settledTo at * <;> omega

end
end GSH.Survey
