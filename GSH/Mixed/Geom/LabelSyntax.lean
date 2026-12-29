module

public import GSH.Mixed.Geom.LabelChart

@[expose] public section

/-! A true cut can be recovered on every assigned wire whose
unassigned projection has the cut. The recovery uses ordered
symbol counts and preserves zero-width records. -/
set_option autoImplicit false
namespace GSH.Joining.Labels
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}

variable {D' : Type} {h : D → D'} {t' u' : Geom.Tape α M D' g.d}


theorem undo (h : D → D') (q : D' → D) (e : NoExit t) :
    mapPayload q (mapPayload h t)=t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    have z : NoExit t := fun _ _ _ _ _ hit => e (hit.prepend [x])
    have a := ih z
    cases x with
    | output j k y =>
      exact (e (k:=k) (j:=j) (y:=y) (r:=t) (x:=0) ⟨[],rfl,rfl⟩).elim
    | _ => exact congrArg (List.cons _) a

theorem interior (q : D' → D) (f : Frame α M D' g.d)
    (e : mapPayload h t=f.interior) : mapPayload q f.interior=t := by
  have absent : NoExit t := by
    intro _ _ _ _ _ closed
    have b := closed.map h
    rw [e] at b
    exact NoExit.interior f b
  rw [←e,undo h q absent]

theorem emit {p : Frame α M D' g.d} (ok : p.Admissible L)
    (e : mapPayload h t=p.emit) : ∃ f : Frame α M D g.d, t=f.emit ∧ f.Admissible L := by
  rw [Frame.emit] at e
  obtain ⟨l,r,rfl,inside,tail⟩ := List.map_eq_append_iff.mp e
  obtain ⟨x,z,rfl,head,empty⟩ := List.map_eq_cons_iff.mp tail
  have eq : z=[] := List.map_eq_nil_iff.mp empty
  subst z
  cases x with
  | output j k y =>
    obtain ⟨rfl,rfl,_⟩ := Symbol.output.inj head
    let q : D' → D := fun _ => y
    refine ⟨p.mapPayload q,?_,ok.map q⟩
    rw [←Frame.map_emit,Frame.emit,mapPayload_append,interior q p inside]
    rfl
  | _ => contradiction


theorem plain_syntax (wf : WellFormed L (mapPayload h t)) : WellFormed L t := by
  generalize e : mapPayload h t=v at wf
  induction wf generalizing t with
  | nil =>
    have empty : t=[] := List.map_eq_nil_iff.mp e
    rw [empty];exact .nil
  | @letter a w _ ih =>
    obtain ⟨sym,z,rfl,first,tail⟩ := List.map_eq_cons_iff.mp e
    cases sym with
    | letter b =>
      obtain rfl := Symbol.letter.inj first
      exact .letter b (ih tail)
    | _ => contradiction
  | @frame f w ok _ ih =>
    obtain ⟨l,v,rfl,old,new⟩ := List.map_eq_append_iff.mp e
    obtain ⟨z,rfl,a⟩ := emit ok old
    exact .frame a (ih new)

end
end GSH.Joining.Labels
