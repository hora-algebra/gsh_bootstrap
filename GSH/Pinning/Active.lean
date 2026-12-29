module

public import GSH.Pinning.PassiveOffers

@[expose] public section

/-!
Choice of one unblocked fine label at a fixed scalar, followed by
a single coarse request for the whole sweep. All zones and all
phases still refer to the same concrete coarse tag. The label
and the direct information may also be kept across the requested
copies.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {z : Int} {r : Role n} {j : P.J} {b : P.B} {u : Int}
    {D : B.Draft z r j b u}

namespace Request
variable (R : Request D)

def admissible (l : P.L) :=
  l.1=(R.hint,R.e) ∧ P.Y.admissible (z%P.D) l ∧
    ¬P.Y.blocked B.W.P.project (B.W.P.A.lists (z/P.D) true) l

theorem fine {excluded : P.L → Prop} (h : Mix.Small excluded P.K) :
    ∃ l, R.admissible l ∧ ¬excluded l := by
  have m := B.W.P.A.small (z/P.D) true
  obtain ⟨l,a,g,v,c⟩ := Scale.available P.H.own (z%P.D) B.W.P.project m h (R.hint,R.e)
  exact ⟨l,⟨a,g,v⟩,c⟩

structure Sweep (l : P.L) (i : Fin P.copies) (o : Fin P.d) where
  t : B.T
  a : Int
  named : R.names t (.inl (l,P.Y.pin (z%P.D),o)) i
  provide : ∀ j : Fin 8, ∀ f : Fin P.m,
    ∃ t' x y, R.Issued i t' x y ∧ t'.1=t ∧
      Digit P.Y.N (x-(P.D*a+P.Y.N*o.val)) ∧
      P.Y.zone j (x-(P.D*a+P.Y.N*o.val)) ∧
      (x-(P.D*a+P.Y.N*o.val))%(P.m:Int)=f.val

theorem active {l : P.L} (a : R.admissible l)
    (e : r=.ordinary ⟨R.hint,false⟩) (i : Fin P.copies) (o : Fin P.d) :
    Nonempty (R.Sweep l i o) := by
  let p : P.Y.Plan P.d := .inl (l,P.Y.pin (z%P.D),o)
  obtain ⟨q⟩ := R.reserve p i
  have h : (B.recd q.t).plan=p := by rw [q.fields.2.1];rfl
  have valid : B.W.answer.valid q.t := by
    intro l' k' i' eq
    change (B.recd q.t).plan=.inl _ at eq
    rw [h] at eq
    have third : l=l' := (Prod.mk.inj (Sum.inl.inj eq)).1
    subst l'
    change ((.ordinary ⟨l.1.1,false⟩,l.1.2) : Info n E)=
      (B.typeOf q.t,(B.recd q.t).payload)
    rw [a.1,q.fields.1.trans e,q.fields.2.1]
    rfl
  refine ⟨⟨q.t,q.a,q.fields,?_⟩⟩
  intro j f
  obtain ⟨v,α,w,place,res⟩ := Coupling.createActive (P:=B.W.P)
    q.left q.right a.2.1 a.2.2 q.sum (R.extension q.fields) h j f
  let x : B.W.P.Arm := ⟨q.t,some v,q.g,q.a,α⟩
  let y : B.W.P.Arm := ⟨q.t,some v,q.h,q.b',z%P.D-α⟩
  have cert : B.W.P.Real x y z := w
  have pos : B.W.Positioned x := by
    intro s e'
    have name : B.typeOf q.t=.ordinary s := e'
    have sm : s=⟨R.hint,false⟩ := Role.ordinary.inj (name.symm.trans (q.fields.1.trans e))
    subst s
    refine ⟨fun _ => ?_,fun c => False.elim (Bool.noConfusion c)⟩
    change B.offset q.t=0
    rw [offset,name,h]
  have eq : B.W.P.physical x-(P.D*q.a+P.Y.N*o.val)=α-P.Y.N*o.val := by
    change α+P.D*q.a-(P.D*q.a+P.Y.N*o.val)=_
    omega
  refine ⟨_,_,_,R.issue cert q.fields valid pos,rfl,?_⟩
  rw [eq]
  refine ⟨?_,place,res⟩
  have pl : P.Y.preL p (some v) α := by
    have fw := cert.1.1.2.1
    change P.Y.preL (B.recd q.t).plan (some v) α at fw
    rwa [h] at fw
  have high : α/P.Y.N=o.val := pl.2.2
  have unit := Ordinary.rem P.Y.np α
  rwa [←high,←Int.emod_def]

end Request
end GSH.Pinning.Assembly

