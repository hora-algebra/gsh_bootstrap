module

public import GSH.Pinning.Prepare

@[expose] public section

/-!
A requested primary, tail bit and optional certificate select a
single coarse pair. The same pair can then be used for the
whole fine sweep. The physical total argument is the scalar in
letters.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {z : Int} {r : Role n} {j : P.J} {b : P.B} {u : Int}
    {D : B.Draft z r j b u}

theorem highDigit (h : Digit B.F.N z) : Digit B.W.P.A.W.N (z/P.D) := by
  have m := h.2
  rw [B.total] at m
  refine ⟨Int.ediv_nonneg h.1 (Int.le_of_lt P.pos),?_⟩
  rw [Int.ediv_lt_iff_lt_mul P.pos,Int.mul_comm]
  exact m

def CutCert (B : Assembly P A k) (r : Role n) (w : Word A) :=
  ∀ i, r=.ordinary i → i.late=true →
    (w.length:Int)<(B.F.lev (i.h.val+1)).d

def Chosen (B : Assembly P A k) (t : B.T) (keys : List (Pos B.G.part)) :=
  ∀ i ∈ keys, ∀ x y, B.G.L t x → B.G.L t y → x i=y i

structure Request (D : B.Draft z r j b u) where
  e : E
  early : P.before e=j
  hint : Fin n
  fit : ∀ f, r=.ordinary f → hint=f.h
  word : Word A
  good : B.CutCert r word
  tail : Bool
  mode : tail=true → z=P.D-1
  bounds : Digit B.F.N z
  spare : Fin (P.K+1)
  keys : List (Pos B.G.part)
  few : keys.length≤P.fix

namespace Request
variable (R : Request D)

def names (t : B.T) (plan : P.Y.Plan P.d) (i : Fin P.copies) :=
  B.typeOf t=r ∧ B.recd t=D.form R.e plan R.tail R.spare ∧
  (r≠.inner → B.fixed t=D.value) ∧ B.G.copy t.1 t.2=i ∧
  (∀ f, r=.ordinary f → f.late=true → B.G.cert t=R.word) ∧ B.Chosen t R.keys ∧ B.sent t z

theorem named {t : B.T} {plan : P.Y.Plan P.d} {i : Fin P.copies}
    (h : R.names t plan i) :
    B.Ready t r j b u D.summary D.value := by
  obtain ⟨v,e,g,_⟩ := h
  refine ⟨v,?_,?_,?_,?_,g⟩
  · rw [proj,e];exact R.early
  · rw [e];rfl
  · rw [pre,e];exact P.residue_eq u
  · rw [e];rfl

theorem extension {t : B.T} {plan : P.Y.Plan P.d} {i : Fin P.copies}
    (h : R.names t plan i) : B.W.P.requested t z := by
  intro ext
  change (B.recd t).tail=true at ext
  rw [h.2.1] at ext
  have e := R.mode ext
  change z/P.D=0 ∧ z%P.D=P.D-1
  have d : Digit P.D z := by have := P.pos;unfold Digit;omega
  exact (Int.ediv_emod_unique P.pos).mpr
    ⟨by rw [Int.mul_zero,Int.add_zero,e],e ▸ d⟩

structure CoarsePair (plan : P.Y.Plan P.d) (i : Fin P.copies) where
  t : B.T
  a : Int
  b' : Int
  g : Int
  h : Int
  fields : R.names t plan i
  left : B.W.P.A.L t g a
  right : B.W.P.A.R t h b'
  sum : a+b'=z/P.D

theorem reserve (plan : P.Y.Plan P.d) (i : Fin P.copies) :
    Nonempty (R.CoarsePair plan i) := by
  let ix := stage r
  obtain ⟨d,da,word⟩ :=
    P.seed.prepare B.G.part k (P.demand k) r R.word R.good D.data
  obtain ⟨t,x,y,label,aux,copy,_,_,_,pins,ready⟩ :=
    B.W.P.A.realize (highDigit R.bounds) ix (R.hint,D.form R.e plan R.tail R.spare) d i R.keys R.few
  let t' : B.T := ⟨ix,t⟩
  have type : B.typeOf t'=r := by
    have hint : B.G.hint t'=R.hint := congrArg Prod.fst label
    rw [typeOf,hint]
    exact resolved _ _ R.fit
  have data : B.G.data t'=D.data := (congrArg Prod.snd aux).trans da
  have fields : R.names t' plan i := by
    refine ⟨type,congrArg Prod.snd label,?_,copy,?_,?_,?_⟩
    · intro late
      rw [fixed,data]
      exact D.data_eq late
    · intro f a e
      exact (congrArg (fun v => v.1.val) aux).trans (word f a e)
    · intro h inL _ _ l l'
      exact (pins h inL _ l).trans (pins h inL _ l').symm
    · rw [sent,stored,data]
      exact Config.ofDigit_val (Ordinary.rem (P.modulus_pos k _ _) z)
  obtain ⟨g,h,l,rr,sum⟩ := D.provides t' (R.named fields)
  obtain ⟨a,b',la,rb,add⟩ := ready g h l rr sum.symm
  exact ⟨⟨t',a,b',g,h,fields,la,rb,add⟩⟩

end Request
end GSH.Pinning.Assembly

