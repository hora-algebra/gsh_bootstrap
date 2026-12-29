module

public import GSH.Cove.Margins

@[expose] public section

/-!
A receiving frame of a pair appears before the next new
hard stop, or is that stop. The intervening sequence, however
long in tape symbols, is shorter than a nonempty frame.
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

theorem no_earlier (wf : WellFormed L (x++y)) (small : headAt x<L) :
    seals x=0 := by
  rcases through_or_clear x with h|ok
  · obtain ⟨u,i,k,z,p,_,hard⟩ := h
    have e : x=u++(.output i k z)::(cutSeal x).2 := by
      have j := combined x
      rw [p,List.append_assoc,List.singleton_append] at j
      exact j.symm
    have out : Finished (x++y) (width u) k i z ((cutSeal x).2++y) :=
      Finished.append ⟨u,e,rfl⟩ _
    have l := out.active_after wf (Kind.active hard)
    have b := (show Finished x (width u) k i z (cutSeal x).2 from ⟨u,e,rfl⟩).bounds
    unfold headAt width at *
    omega
  exact ok

theorem slice_frame (f : Frame A M (Record D M V b Aux) d)
    (y : Program A M V D b Aux d) :
    ∃ r, (cutSeal (f.emit++y)).1=f.emit++r := by
  by_cases hard : f.kind.hard
  · exact ⟨[],by rw [(f.through hard).split,List.append_nil]⟩
  have ok : seals f.emit=0 := by rw [Frame.seals_emit,ite_eq_right hard]
  exact ⟨_,by rw [clear ok]⟩

theorem kept (large : 3*d<L) (wf : WellFormed L v)
    (old : ActiveFrame L t u f v)
    (newer : ActiveFrame L t' w g (cutSeal v).1)
    (same : West (name u f) (name w g)) (hit : (name u f).Mate c L t) :
    ∃ c', (name w g).Mate c' L t' ∧ c'.data=c.data ∧
      (name u f).output+c'.input=(name w g).output+c.input ∧
      (name u f).output+c'.output=(name w g).output+c.output := by
  obtain ⟨a,x,y,rfl,act,ok,rfl⟩ := after old hit.2.1 hit.2.2.1 (by omega)
  have close := hit.positions.2
  change headAt (u++f.emit++a)≤_ at close
  rw [head_advance,width_advance] at close
  rw [List.append_assoc] at wf
  have no := no_earlier wf (by omega)
  obtain ⟨r,e⟩ := slice_frame x y
  have last : (cutSeal (a++x.emit++y)).1=a++x.emit++r := by
    rw [List.append_assoc,clear no,e,List.append_assoc]
  have k : (name (w++g.emit++a) x).Known L t' :=
    known (v:=r) act ok (by rw [newer.text,last];simp only [List.append_assoc])
  have h : (name u f).output+(name (w++g.emit++a) x).input=
      (name w g).output+(name (u++f.emit++a) x).input := by
    change _+headAt (_++a)=_+headAt (_++a)
    rw [head_advance,width_advance,head_advance,width_advance]
    omega
  refine ⟨_,mate_move (c:=name (u++f.emit++a) x) (c':=name (w++g.emit++a) x)
    same ⟨rfl,rfl,rfl⟩ (known newer.active newer.valid newer.text) k h hit,rfl,h,?_⟩
  change _+(headAt (w++g.emit++a)+x.writing.length)=_+(headAt (u++f.emit++a)+x.writing.length)
  change _+headAt (_++a)=_+headAt (_++a) at h
  omega

end Cove
end
end GSH.Fixture

