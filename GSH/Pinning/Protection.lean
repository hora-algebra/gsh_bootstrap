module

public import GSH.Pinning.Veto

@[expose] public section

/-!
Simultaneous selection against the prospective veto lists.
The prospective scalar comparisons charge the digit budget,
the set of veto targets charges one spare and one fine label
per target. Both selections are independent of the tags to be
used at the receiving positions.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {z : Int} {r : Role n} {j : P.J} {b : P.B} {u : Int}
    {D : B.Draft z r j b u}

structure Protection (B : Assembly P A k) (veto display : Int → Prop) where
  spare : Fin (P.K+1)
  safe : ∀ z, veto z → ¬B.taken z spare
  loss : Mix.Small veto P.K
  keys : List (Pos B.G.part)
  few : keys.length≤P.fix
  enough : ∀ i, slot B.W.P.A display (some i) → i∈keys

theorem protect (B : Assembly P A k) {veto display : Int → Prop} {d : Nat}
    (h : Mix.Small veto P.K) (g : Mix.Small display d) (fits : d*d≤P.fix) :
    Nonempty (Protection B veto display) := by
  obtain ⟨s,r⟩ := B.spare h
  obtain ⟨l,n,e⟩ := fields B.W.P.A g
  exact ⟨⟨s,r,h,l,Nat.le_trans n fits,e⟩⟩

namespace Request
variable {veto display : Int → Prop} {i : Fin P.copies} {x y : Int}
    {t : B.F.Tag} {R : Request D} {q : Protection B veto display}

structure Uses (R : Request D) (q : Protection B veto display) : Prop where
  spare : R.spare=q.spare
  keys : R.keys=q.keys

theorem Uses.fine (_h : R.Uses q) :
    ∃ l, R.admissible l ∧ ∀ z, veto z → ¬B.low z l := by
  obtain ⟨l,a,b⟩ := R.fine (B.fineLoss q.loss)
  exact ⟨l,a,fun z e d => b ⟨z,e,d⟩⟩

theorem Uses.clear (h : R.Uses q) (pair : R.Issued i t x y)
    (fine : ∀ l w a, (B.recd t.1).plan=.inl (l,w,a) → ∀ z, veto z → ¬B.low z l) :
    ∀ z, veto z → ¬B.marked z t.1 := by
  intro z hz
  apply B.permitted
  · rw [pair.2.2.2.2.2.1,h.spare]
    exact q.safe _ hz
  · exact fun l a b e => fine l a b e _ hz

theorem Uses.verify (h : R.Uses q) (pair : R.Issued i t x y)
    (e : r≠.inner) {x' : Int} (l' : B.F.L t x') :
    passes B.W.P.A display (z/P.D)=passes B.W.P.A display ((x'+y)/P.D) := by
  obtain ⟨⟨name,_,left,right,sum⟩,_,_,_,_,_,pinned,_⟩ := pair
  have no : (B.F.info t).1≠.inner := by rw [name];exact e
  rw [h.keys] at pinned
  rw [←sum]
  exact B.witnessed left l' right no pinned q.enough

theorem Uses.passive (h : R.Uses q) {α : Int} (d : Digit P.D α) (i : Fin P.copies) :
    ∃ t x y, R.Issued i t x y ∧ (∀ z, veto z → ¬B.marked z t.1) ∧
      B.Aphase t.1=α ∧
      (∀ f, r=.ordinary f → f.late=true → B.F.offset t=α+P.D*D.value) := by
  obtain ⟨t,x,y,issued,spec,yes⟩ := R.passive d i
  exact ⟨t,x,y,issued,h.clear issued (by rw [spec];simp),yes⟩

theorem Uses.active (h : R.Uses q) (e : r=.ordinary ⟨R.hint,false⟩) (o : Fin P.d) :
    ∃ l, ∀ i : Fin P.copies, ∃ S : R.Sweep l i o, ∀ z, veto z → ¬B.marked z S.t := by
  obtain ⟨l,a,safe⟩ := h.fine
  refine ⟨l,?_⟩
  intro i
  obtain ⟨s⟩ := R.active a e i o
  have pos : 0<P.m := P.Y.positive
  obtain ⟨t,x,y,g,hit,_⟩ := s.provide 0 ⟨0,pos⟩
  refine ⟨s,?_⟩
  rw [←hit]
  apply h.clear g
  intro v w j f
  rw [hit,s.named.2.1] at f
  have eq : l=v := (Prod.mk.inj (Sum.inl.inj f)).1
  exact eq ▸ safe

end Request
end GSH.Pinning.Assembly

