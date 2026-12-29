module

public import GSH.Relocation.Cost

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

variable {x x' : Nat}

/-- A common interval around two corresponding sites. The inequalities
    at both ends are in clock time and include room for the slot. -/
structure Strip (F : Almanac T R s C L Y) (t v u : Geom.Tape A M Y g.d)
    (n m i i' x x' k : Nat) : Prop where
  old : WellFormed L t
  clip : SamePast t v x
  exposed : (F.line t).Exposed (F.line v) x
  atSite : (F.line t).site x
  late : Late F v u n m
  pos : i+m=i'+n
  endAt : x+m=x'+n
  size : n+2*s.δ≤i
  early : (F.line t).clock s.δ n+(k+200)*s.δ≤(F.line t).clock s.δ i
  small : (F.line u).clock s.δ m+(k+200)*s.δ≤(F.line u).clock s.δ i'
  far : (F.line t).clock s.δ i+(k+200)*s.δ<(F.line t).clock s.δ x
  high : (F.line u).clock s.δ i'+(k+200)*s.δ<(F.line u).clock s.δ x'

theorem Link.strip (h : Link F t v u n m i i' fore aft)
    (left : k+202≤fore) (right : k+200≤aft) :
    ∃ x x', Strip F t v u n m i i' x x' k := by
  obtain ⟨x,after,copy,shared,valid,far⟩ := h.extend (q:=i) (Nat.le_add_right ..)
  have lo := h.long (k:=2) (by omega)
  let x' := x+m-n
  have eq : x+m=x'+n := by unfold x';omega
  have high := Nat.mul_le_mul_right s.δ right
  refine ⟨x,x',h.old,copy,shared,valid,h.past,h.pos,eq,lo,?_,h.roomAt left,by omega,?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : k+200≤fore)) _) h.room
  have := h.past.cost h.pos eq lo (Nat.le_of_lt after)
  rw [←h.startCost,←shared.clock valid (Nat.le_refl _)] at this
  omega

end
end GSH.Relocation
