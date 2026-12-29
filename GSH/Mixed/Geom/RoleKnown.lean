module

public import GSH.Mixed.Geom.RoleShift

@[expose] public section

/-! A nonempty declaration strictly beyond the history
belongs wholly to the well-formed common suffix. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}


namespace Spot

variable {μ Y : Type} {β : Basis α M Y d}
  {p w : Geom.Tape α M Y d}

theorem put (ok : Spot L w i j β) (l : Geom.Tape α M Y d) :
    Spot L (l++w) (headAt l+i) (headAt l+j) β := by
  obtain ⟨u,f,v,h,rfl,rfl,rfl⟩ := ok
  exact ⟨l++u,f,v,⟨by simp only [h.text,List.append_assoc],h.active,h.valid⟩,
    head_advance ..,by rw [endAt,endAt,head_advance,Nat.add_assoc],rfl⟩

theorem crop (ok : Spot L (p++w) i j β)
    (wf : WellFormed L w) (low : headAt p<j) (pos : 0<L) :
    headAt p≤i ∧ Spot L w (i-headAt p) (j-headAt p) β := by
  obtain ⟨u,f,v,h,uq,eq,code⟩ := ok
  have z := finish_here h.text
  rw [eq] at z
  rcases z.split with ⟨_,e,_⟩|seen
  · have := e.bounds
    unfold width headAt at *
    omega
  obtain ⟨r⟩ := seen.display wf
  have yes : Spot L w (headAt r.pre) (endAt r.pre r.frame) (Basis.erase r.frame) :=
    here ⟨r.eq,by rw [←r.kind];exact h.active,r.valid⟩
  have last : endAt r.pre r.frame=j-headAt p := by
    have := r.place
    unfold endAt headAt width at *
    omega
  rw [last] at yes
  have next := yes.put p
  rw [Nat.add_sub_of_le (Nat.le_of_lt low)] at next
  obtain ⟨h₁,h₂⟩ := sameend ⟨u,f,v,h,uq,eq,code⟩ next pos
  rw [h₁,h₂,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right ..,yes⟩

end Spot

namespace Late
variable (h : Late F t u x y)
include h

theorem start (old : a.Known L t) (low : x<a.output) : x≤a.input := by
  obtain ⟨l,r,w,rfl,rfl,rfl,rfl,z⟩ := h
  exact (Spot.crop old z.tail low F.length_pos).1

theorem known (old : a.Known L t) (low : x<a.output) :
    ∃ a', a'.Known L u ∧ a.Shift a' x y := by
  obtain ⟨l,r,w,rfl,rfl,rfl,rfl,z⟩ := h
  obtain ⟨early,k⟩ := Spot.crop old z.tail low F.length_pos
  exact ⟨⟨a.data,_,_⟩,k.put r,rfl,by simp only;omega,by simp only;omega⟩

theorem identify (old : a.Known L t) (low : x<a.output)
    (new : a'.Known L u) (eq : a.output+y=a'.output+x) :
    a.Shift a' x y := by
  obtain ⟨c,e,s⟩ := h.known old low
  have := s.output
  rw [←e.same new F.length_pos (by omega)]
  exact s

end Late

end
end GSH.Mixed.Cold
