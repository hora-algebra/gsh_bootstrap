module

public import GSH.Mixed.Geom.LabelSyntax

@[expose] public section

/-! Cutting on bare geometry and then restoring any external
assignment. The cut retains its position and its price on the
assigned tape. -/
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

variable {G : Almanac T R s C L D'} {hd : Listed D}
    {a' b' w' v' : Geom.Tape α M D' g.d}


theorem cut_lift (hd : Listed D) (fin : G.Final) (endAt : Boundary.AtLast G)
    (read : CommonCut G (mapPayload h t) a' w' j k) :
    ∃ l w, mapPayload h l=a' ∧ mapPayload h w=w' ∧ CommonCut (over G hd) t l w j k := by
  obtain ⟨l,w,rfl,e,f⟩ := List.map_eq_append_iff.mp read.whole
  have wf := plain_syntax (h:=h) read.whole_ok
  have old : WellFormed L l := plain_syntax (h:=h) (by rw [show mapPayload h l=a' from e];exact read.prefix_ok)
  have new := drop_prior old wf
  have size := read.size
  change mapPayload h l=a' at e
  rw [←e,headAt,mapPayload_letters] at size
  refine ⟨l,w,e,f,rfl,old,size,⟨l,rfl,old,size⟩,new,?_,?_⟩
  · unfold Short
    rw [line G hd fin endAt h wf]
    exact read.port.early
  rw [line G hd fin endAt h wf]
  exact read.port.wide

theorem viewport_map (fin : G.Final) (endAt : Boundary.AtLast G)
    (h : D → D') (read : Viewport (over G hd) t w j k n m) :
    Viewport G (mapPayload h t) (mapPayload h w) j k n m := by
  obtain ⟨l,rfl,pt,e⟩ := read.left
  have wf := pt.append read.right
  refine ⟨⟨mapPayload h l,mapPayload_append _ _ _,pt.map _,?_⟩,read.right.map h,?_,?_⟩
  · rw [headAt,mapPayload_letters];exact e
  · unfold Short
    rw [←line G hd fin endAt h wf]
    exact read.early
  rw [←line G hd fin endAt h wf]
  exact read.wide

end
end GSH.Joining.Labels
