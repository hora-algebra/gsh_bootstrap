module

public import GSH.Wake.Berth

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Fixture
open scoped Classical
noncomputable section

namespace PortRight
variable {A M V Y I P : Type} {d : Nat} {T : Action A M V}
    {q : Inquiry (Geom.Symbol A M Y d) I V} {read : q.Reader}
    {x y w : Wire A M Y P d} {f : Geom.Frame A M (Y × P) d}
    {z z' : read.Display}

def admitAt (T : Action A M V) (read : q.Reader)
    (z : read.Display) (w : Wire A M Y P d) :=
  (read.pass T z (cutSeal w.bare).1).2

theorem extend (H : Interface read P) (e : admitAt T read z w=admitAt T read z' w) :
    (H.walk T z w).2=(H.walk T z' w).2 := by
  have eq : (H.walk T z (cutSeal w).1).2=(H.walk T z' (cutSeal w).1).2 :=
    (H.first T z w).trans (e.trans (H.first T z' w).symm)
  rcases through_or_clear w with h|h
  · have both := Prod.ext ((H.through T z h).2 z') eq
    rw [←combined w,H.walk_append,H.walk_append T z',both]
  rw [noSeal h] at eq
  exact eq

theorem hinge (H : Interface read P) (a : seals x=0)
    (value : admitAt T read z (x++f.emit++w)=if f.kind.hard then z'.2 else admitAt T read z' w)
    (control : f.kind.hard → H.reset f.endTrim f.kind f.payload.1 f.payload.2=z'.1) :
    (H.walk T z (x++f.emit++w)).2=(H.walk T z' w).2 := by
  rw [H.walk_append]
  split at value
  · next hard =>
    have before : Through (x++f.emit) :=
      ⟨x++f.interior,f.endTrim,f.kind,f.payload,by rw [List.append_assoc]; rfl,
        by simp [a],hard⟩
    have first := H.first T z (x++f.emit++w)
    rw [before.split] at first
    have result : H.walk T z (x++f.emit)=z' := by
      refine Prod.ext ?_ (first.trans value)
      rw [Frame.emit,←List.append_assoc]
      exact (congrArg Prod.fst (H.sealed T z (t:=x++f.interior)
        (i:=f.endTrim) (u:=f.payload) (by simp [a]) hard)).trans (control hard)
    rw [result]
  · next soft =>
    have plain : seals (x++f.emit)=0 := by rw [seals_append,a,f.seals_emit,ite_eq_right soft]
    have first := H.first T z (x++f.emit++w)
    rw [Tape.clear plain] at first
    change (H.walk T z ((x++f.emit)++(cutSeal w).1)).2=_ at first
    rw [H.walk_append,H.first] at first
    exact extend H (first.trans value)

end PortRight
end
end GSH.Mixed.Cold

