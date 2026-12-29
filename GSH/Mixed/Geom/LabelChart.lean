module

public import GSH.Mixed.Geom.LabelPlace

@[expose] public section

/-! Lifting a geometric chart to a larger finite output
alphabet. The actual clock and all sites on legal tapes are
preserved exactly. -/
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


theorem chart_unique {x y : GSH.Sites.Raw s} (a : x.stop=y.stop)
    (b : x.signal=y.signal) (c : x.center=y.center)
    (d : x.compulsory=y.compulsory) (e : x.scalar=y.scalar) : x=y := by
  cases x
  cases y
  simp_all only

variable (G : Almanac T R s C L D') (hd : Listed D)

def over : Almanac T R s C L D := Almanac.canonical T R C G.space G.ha G.hm hd G.P

theorem final : (over G hd).Final := fun _ => rfl

theorem last : Boundary.AtLast (over G hd) := fun _ => rfl

theorem ruler (endAt : Boundary.AtLast G) (h : D → D') (t : Geom.Tape α M D g.d) :
    (over G hd).ruler t=G.ruler (mapPayload h t) := by
  rw [Almanac.ruler,Almanac.ruler,last,endAt,sight,headAt,headAt,mapPayload_letters]
  rfl

theorem charts (fin : G.Final) (endAt : Boundary.AtLast G)
    (h : D → D') (wf : WellFormed L t) :
    (over G hd).chart t=G.chart (mapPayload h t) := by
  apply chart_unique
  · change (over G hd).stop t=G.stop (mapPayload h t)
    rw [final,fin,stop s h wf]
  · change GSH.Sites.Minima.active s C (observed T R t) ((letters t).length+1)=
      GSH.Sites.Minima.active s C (observed T R (mapPayload h t))
        ((letters (mapPayload h t)).length+1)
    rw [sight,mapPayload_letters]
  · exact (center_eq T R h G.space wf).symm
  · exact (compulsory_eq T R h G.space wf).symm
  exact congrArg Ruler.scalar (ruler G hd endAt h t)

theorem line (fin : G.Final) (endAt : Boundary.AtLast G)
    (h : D → D') (wf : WellFormed L t) :
    (over G hd).line t=G.line (mapPayload h t) :=
  congrArg GSH.Sites.Raw.line (charts G hd fin endAt h wf)

end
end GSH.Joining.Labels
