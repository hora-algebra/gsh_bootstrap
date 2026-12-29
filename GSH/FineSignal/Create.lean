module

public import GSH.FineSignal.Unique

@[expose] public section

set_option autoImplicit false
namespace GSH.FineSignal.Coupling
open Coarse Stages Multiple Ordinary
variable {L H : Type} {r δ : Int} {m d s k c : Nat}
variable {E : Fin s → Type} {U : Demand s}
variable {G : Dispatch E U δ k c} {S : Scale L H m r}
variable {P : Coupling G S d} {x y x' y' : P.Arm} {z v : Int}

variable {t : P.T} {a b α β g h Z : Int}

def Real (P : Coupling G S d) (x y : P.Arm) (Z : Int) :=
  P.Lhs x ∧ P.Rhs y ∧ P.Together x y ∧ P.physical x+P.physical y=Z

def requested (P : Coupling G S d) (t : P.T) (Z : Int) :=
  P.extension t=true → Z/P.D=0 ∧ Z%P.D=P.D-1

theorem obtainPair {e : Option S.T} (l : P.A.L t g a) (q : P.A.R t h b)
    (ok : P.admissible t) (lf : S.preL (P.target t) e α) (rf : S.preR (P.target t) e β)
    (sum : a+b=Z/P.D) (low : α+β=Z%P.D) (mode : P.requested t Z) :
    P.Real ⟨t,e,g,a,α⟩ ⟨t,e,h,b,β⟩ Z := by
  let x : P.Arm := ⟨t,e,g,a,α⟩
  let y : P.Arm := ⟨t,e,h,b,β⟩
  have left : P.left x := ⟨l,lf,ok⟩
  have right : P.right y := ⟨q,rf,ok⟩
  have eq : P.Together x y := ⟨rfl,rfl⟩
  have pair := certify left right eq (fun e =>
    ⟨sum.trans (mode e).1,low.trans (mode e).2⟩)
  refine ⟨pair.1,pair.2,eq,?_⟩
  rw [total];change α+β+P.D*(a+b)=Z
  rw [low,sum,Int.emod_add_mul_ediv]

theorem createPassive (l : P.A.L t g a) (q : P.A.R t h b)
    (ha : Digit P.D α) (sum : a+b=Z/P.D) (mode : P.requested t Z)
    (plan : P.target t=.inr (S.index ha,S.index (rem P.dp Z))) :
    P.Real ⟨t,none,g,a,α⟩ ⟨t,none,h,b,Z%P.D-α⟩ Z := by
  have real := Scale.passivePlan ha (rem P.dp Z)
  apply obtainPair l q _ _ _ sum (by omega) mode
  · unfold admissible;rw [plan];trivial
  · rw [plan];exact real.1
  · rw [plan];exact real.2

theorem createActive {w : L} {i : Fin d} (l : P.A.L t g a) (q : P.A.R t h b)
    (ok : S.admissible (Z%P.D) w) (good : ¬S.blocked P.project (P.A.lists (Z/P.D) true) w)
    (sum : a+b=Z/P.D) (mode : P.requested t Z)
    (plan : P.target t=.inl (w,S.pin (Z%P.D),i))
    (j : Fin 8) (f : Fin m) :
    ∃ u α, P.Real ⟨t,some u,g,a,α⟩ ⟨t,some u,h,b,Z%P.D-α⟩ Z ∧
      S.zone j (α-S.N*i.val) ∧ (α-S.N*i.val)%(m:Int)=f.val := by
  obtain ⟨u,α,la,ra,place,phase⟩ := Scale.active (rem P.dp Z) ok i j f
  refine ⟨u,α,?_,place,phase⟩
  apply obtainPair l q _ _ _ sum (by omega) mode
  · unfold admissible
    rw [plan]
    rw [←sum,Place.confirmed l q] at good
    exact good
  · rw [plan];exact la
  · rw [plan];exact ra

end GSH.FineSignal.Coupling
