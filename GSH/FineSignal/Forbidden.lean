module

public import GSH.FineSignal.Projection

@[expose] public section

/-!
The two narrow indications at the true residual scalar force a
wide indication readable from one of the two projections.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
variable {L H : Type} {r : Int} {m : Nat}
variable {S : Scale L H m r} {z a b : Int} {l : L} {t u : S.T} {x y : S.X}

theorem detectR (r₁ : S.Rep a x) (r₂ : S.Rep b y)
    (near : Close S.N r (a+b) z) (hit : S.signal z l)
    (zero : ∀ i, S.A.extra x (S.A.owner l,true,i)=0) :
    S.A.hits true (S.A.extra y) (S.A.owner l) true l := by
  apply Scheme.enlarge _ (hit.2 true)
  intro i
  have e := carry r₁ r₂ near (.inr (S.A.owner l,true,i))
  change Close S.A.pal.B r (S.A.extra x _+S.A.extra y _) _ at e
  rw [zero,Int.zero_add] at e
  exact e.symm

theorem detectL (r₁ : S.Rep a x) (r₂ : S.Rep b y)
    (near : Close S.N r (a+b) z) (hit : S.signal z l)
    (zero : ∀ i, S.A.extra y (S.A.owner l,false,i)=0) :
    S.A.hits true (S.A.extra x) (S.A.owner l) false l := by
  apply Scheme.enlarge _ (hit.2 false)
  intro i
  have e := carry r₁ r₂ near (.inr (S.A.owner l,false,i))
  change Close S.A.pal.B r (S.A.extra x _+S.A.extra y _) _ at e
  rw [zero,Int.add_zero] at e
  exact e.symm

theorem zero_value {I : Type} (b : Base I) (l : List I) : value b (fun _ => 0) l=0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [value,ih]

theorem zero_rep (S : Scale L H m r) : S.Rep 0 (fun _ => 0) := by
  refine ⟨fun i => by have := S.A.base.pos i;change Signed (S.A.base.B i) 0; unfold Signed;omega,0,0,?_,?_⟩
  · have := S.pp;unfold Signed;omega
  · have e : S.pack (fun _ => 0)=0 := zero_value S.A.base S.A.seq
    rw [e];simp

theorem detects {p q : S.View} {e f}
    (left : S.Left p e a) (right : S.Right q f b)
    (near : Close S.N r (a+b) z) (hit : S.signal z l) : S.forbid p q l := by
  unfold forbid
  by_cases first : S.special p (S.A.owner l)
  · exact .inl first
  by_cases second : S.special q (S.A.owner l)
  · exact .inr (.inl second)
  refine .inr (.inr ?_)
  rcases p with ⟨g,h⟩|⟨i,j⟩
  · cases e with
    | none => exact False.elim left
    | some t =>
      obtain ⟨lab,x,lx,rep,_⟩ := left
      have away : S.A.owner l≠S.A.group t := by
        unfold Scheme.group; rw [lab]; exact Ne.symm first
      have leftrep := (repL lx).replace rep
      have detect := fun {y} (u : S.Rep b y) =>
        detectR leftrep u near hit (Scheme.foreignL lx.1.2 away)
      rcases q with ⟨k,w⟩|⟨i,j⟩
      · cases f with
        | none => exact False.elim right
        | some t =>
          obtain ⟨_,y,u,v,hy,rep,_,e⟩ := right
          have d := detect ((repR hy).replace rep)
          rw [e _ (Ne.symm second)] at d
          exact d
      · cases f with
        | some _ => exact False.elim right
        | none =>
          change j=S.pin b at right
          subst j
          change S.A.hits true (S.A.extra (S.read (S.pin b))) _ _ _
          rw [readPin]
          exact detect (S.passive _)


  · cases e with
    | some _ => exact False.elim left
    | none =>
      change i=S.pin a at left
      subst i
      rcases q with ⟨k,w⟩|⟨i,j⟩
      · cases f with
        | none => exact False.elim right
        | some t =>
          obtain ⟨lab,y,u,v,hy,rep,_⟩ := right
          have away : S.A.owner l≠S.A.group t := by
            unfold Scheme.group; rw [lab]; exact Ne.symm second
          change S.A.hits true (S.A.extra (S.read (S.pin a))) _ _ _
          rw [readPin]
          exact detectL (S.passive _) ((repR hy).replace rep) near hit
            (Scheme.foreignR hy.1.2 away)
      · cases f with
        | some _ => exact False.elim right
        | none =>
          change j=S.pin b at right
          subst j
          change S.A.hits true (S.A.extra (S.decode (((S.pin a).val:Int)+(S.pin b).val))) _ _ _
          rw [pinned,pinned,S.same (Int.add_emod ..).symm]
          exact detectR S.zero_rep (S.passive (a+b)) (by rwa [Int.zero_add]) hit
            (fun i => rfl)

end GSH.FineSignal.Scale
