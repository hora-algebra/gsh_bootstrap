module

public import GSH.Mixed.Geom.LabelRead
public import GSH.Joining.Early

@[expose] public section

/-! The protected calculation is performed on the ordinary alphabet.
The resulting common suffix is literal even before the parallel
assignment track is erased. -/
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


/-- A common receiving suffix through an assigned contact. -/
structure Assigned (G : Almanac T R s C L D') (h : D → D')
    (a' w' : Geom.Tape α M D' g.d) (t u z : Geom.Tape α M D g.d)
    (j j' k n : Nat) : Prop where
  left : ∃ l, t=l++z ∧ WellFormed L l ∧ mapPayload h l=a'
  right : ∃ r, u=r++z ∧ WellFormed L r ∧ headAt r=j'+k
  tail : WellFormed L z
  sender : CommonCut G (mapPayload h t) a' (mapPayload h z) j k
  receiver : Viewport G (mapPayload h u) (mapPayload h z) j' k 198 445
  common : Beyond G w' (mapPayload h z) n

theorem receive (fin : G.Final) (endAt : Boundary.AtLast G)
    (start : CommonCut G t' a' w' j k) (next : WellFormed L t)
    (sight : Inward G t' (mapPayload h t) j (n+345))
    (small : L≤80*g.base) (pair : Common (over G hd) t u j j') :
    ∃ z, Assigned G h a' w' t u z j j' k n := by
  obtain ⟨z,chosen⟩ := start.persists fin (next.map h) sight (by omega)
  obtain ⟨l,w,e,rfl,hit⟩ := cut_lift hd fin endAt chosen
  have a := pair.receive (final G hd) small hit.port
  exact ⟨w,⟨l,hit.whole,hit.prefix_ok,e⟩,a.left,hit.port.right,chosen,
    viewport_map fin endAt h a,start.reset fin chosen sight⟩


theorem matched {K : Geom.Control R} {u₁ u₂ : Word α}
    {o₁ o₂ : Run α → Prior → D} (hd : Listed D) (fin : G.Final) (endAt : Boundary.AtLast G)
    (start : CommonCut G t' a' w' (K.coord u₁ a) k)
    (room : inwardSpace s g C (n+345))
    (cover : Protected R t' (mapPayload h t) (K.coord u₁ a) (Trial.reach g))
    (small : L≤80*g.base) (pair : TwinSuffix T K u₁ u₂ a b o₁ o₂ t u) :
    ∃ z, Assigned G h a' w' t u z (K.coord u₁ a) (K.coord u₂ b) k n := by
  have wf : WellFormed L t := by rw [pair.left.text];exact (K.project_syntax ..).shorter small
  have wf' : WellFormed L u := by rw [pair.right.text];exact (K.project_syntax ..).shorter small
  exact receive (hd:=hd) fin endAt start wf
    (cover.inward fin room start.whole_ok (wf.map h) (Nat.le_refl _)) small
    (early pair wf wf')

end
end GSH.Joining.Labels
