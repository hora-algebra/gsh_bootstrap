module

public import GSH.Relocation.Steps

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open GSH.Lanes
variable {x x' : Nat} {P : Path (F.line u)}
namespace Strip
theorem path (e : Strip F t v u n m i (P.time j) x x' k)
    (before : j<q) (through : q≤P.last)
    (span : P.cost s.δ q≤P.cost s.δ j+k*s.δ) :
    Lanes.Route P (F.line t) n m j q := by
  have cost : ∀ h, j≤h → h≤q → P.cost s.δ h≤P.cost s.δ j+k*s.δ :=
    fun h _ lt => Nat.le_trans (P.monotone _ lt through) span
  have pos : ∀ h, j≤h → h≤q → P.time j≤P.time h :=
    fun _ l r => P.order l (Nat.le_trans r through)
  refine ⟨before,through,by have := e.pos;have := e.size;omega,?_,?_,?_,?_⟩
  · intro r a b
    have le := (e.inRange (pos _ a b) (cost _ a b)).2.2.1
    exact Nat.lt_of_le_of_lt le e.exposed.live
  · intro r a b
    obtain ⟨eq,lo,hi,_⟩ := e.inRange (pos _ a b) (cost _ a b)
    rw [e.exposed.same _ hi,e.late.site eq lo]
    exact P.atSite _ (Nat.le_trans b through)
  · intro r a b
    obtain ⟨eq,lo,hi,_⟩ := e.inRange (pos _ a b) (cost _ a b)
    rw [e.exposed.post _ hi,e.late.post eq lo]
    exact id
  intro r a b
  exact e.step (pos _ a (Nat.le_of_lt b)) (cost _ a (Nat.le_of_lt b))

end Strip

end
end GSH.Relocation
