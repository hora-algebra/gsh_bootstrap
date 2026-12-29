module

public import GSH.Cove.Close

@[expose] public section

/-!
An actual mate always lies on the continuation strictly
after the previous closing, in the order of tape symbols.
The intervening symbols need not include any letter.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
variable {a a' c c' z z' : PortRef A M V D b Aux d}
    {u v w x t y r t' : Program A M V D b Aux d}
    {f g : Frame A M (Record D M V b Aux) d}

theorem after (p : ActiveFrame L t u f v) (late : c.Known L t)
    (le : (name u f).output≤c.input) (pos : 0<L) :
    ∃ x g y, v=x++g.emit++y ∧ g.kind≠.passive ∧ g.Admissible L ∧
      name (u++f.emit++x) g=c := by
  obtain ⟨w,g,y,h,s,l,e⟩ := late
  change endAt u f≤c.input at le
  have earlier : u.length<w.length := by
    rcases Nat.lt_trichotomy u.length w.length with v|v|v
    · exact v
    · obtain ⟨rfl,_,_⟩ := p.same h v
      have := p.length
      omega
    have := h.before p v
    have := p.length
    have := h.length
    omega
  obtain ⟨x,rfl,k⟩ := p.later h earlier
  refine ⟨x,g,y,k,h.active,h.valid,?_⟩
  cases c
  exact PortRef.mk.injEq .. |>.mpr ⟨e,s,l⟩

theorem relocate (pos : 0<L)
    (old : ActiveFrame L t u f v) (newer : ActiveFrame L t' w g (v++r))
    (same : West (name u f) (name w g)) (hit : (name u f).Mate c L t) :
    ∃ c', (name w g).Mate c' L t' ∧ c'.data=c.data ∧
      (name u f).output+c'.input=(name w g).output+c.input ∧
      (name u f).output+c'.output=(name w g).output+c.output := by
  obtain ⟨a,x,y,rfl,act,ok,rfl⟩ := after old hit.2.1 hit.2.2.1 pos
  have k : (name (w++g.emit++a) x).Known L t' :=
    known (v:=y++r) act ok (by rw [newer.text];simp only [List.append_assoc])
  have h : (name u f).output+(name (w++g.emit++a) x).input=
      (name w g).output+(name (u++f.emit++a) x).input := by
    change _+headAt (_++a)=_+headAt (_++a)
    rw [head_advance,width_advance,head_advance,width_advance]
    omega
  refine ⟨_,mate_move (c:=name (u++f.emit++a) x) (c':=name (w++g.emit++a) x) same ⟨rfl,rfl,rfl⟩
    (known newer.active newer.valid newer.text) k h hit,rfl,h,?_⟩
  change _+(headAt (w++g.emit++a)+x.writing.length)=_+(headAt (u++f.emit++a)+x.writing.length)
  change _+headAt (_++a)=_+headAt (_++a) at h
  omega

end Cove
end
end GSH.Fixture

