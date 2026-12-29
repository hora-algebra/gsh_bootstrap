module

public import GSH.Scaled.History

@[expose] public section

/-!
The late certificate, of length bounded by the ordinary trial,
and a further arbitrary finite demand based on earlier modules.
Guard data can be included in the latter. There is no requirement
for an inner certificate to describe its own future addresses.
-/
set_option autoImplicit false
namespace GSH.Scaled
open Ordinary Stages Coarse Multiple Physical
variable {σ δ : Int} {k n f c : Nat} {A E : Type}

namespace Seed
variable (S : Seed σ)

noncomputable def limit (k : Nat) (i : Index n) (h : History i) :=
  Ordinary.limit (S.preview k i h) (index i)

def records (A : Type) (k : Nat) (U : Demand (n+4)) : Demand (n+4) :=
  fun i h => {w : Word A // w.length ≤ (S.limit k i h).toNat} × U i h

theorem listed (a : Listed A) (U : Demand (n+4)) (h : ∀ i p, Listed (U i p))
    (k : Nat) : ∀ i p, Listed (S.records A k U i p) := by
  intro i p
  obtain ⟨l,all⟩ := a
  let m := (S.limit k i p).toNat
  have r : Mix.Small (fun w : Word A => w.length≤m) (boundedWords l m).length :=
    ⟨_,Nat.le_refl _,fun _ bound => mem_boundedWords all bound⟩
  have z : Listed {w : Word A // w.length≤m} := by
    obtain ⟨u,_,cover⟩ := r.inverse (r:=fun _ : {w : Word A // w.length≤m} => True)
      Subtype.val (fun y _ => y.property) (fun _ _ _ _ eq => Subtype.ext eq)
    exact ⟨u,fun y => cover y trivial⟩
  exact z.prod (h i p)

theorem cert (p : Parts (n+4)) (k : Nat) (j : High.Family n) :
    S.limit k (late j.h) (past p (late j.h))=((S.root p k).a.lev (j.h.val+1)).d := by
  have e : index (late j.h)=j.h.val+1 := by
    simp [late,index,show j.h.val+2≤n+1 by omega]
  rw [limit,e]
  exact S.previous p k j.h

def allowed (p : Parts (n+4)) (k : Nat) (r : Role n) (w : Word A) :=
  ∀ j, r=.ordinary j → j.late=true →
    (w.length:Int)<((S.root p k).a.lev (j.h.val+1)).d

theorem prepare (p : Parts (n+4)) (k : Nat) (U : Demand (n+4)) (r : Role n)
    (w : Word A) (ok : S.allowed p k r w) (u : U (stage r) (past p (stage r))) :
    ∃ d : S.records A k U (stage r) (past p (stage r)),
      d.2=u ∧ ∀ j, r=.ordinary j → j.late=true → d.1.val=w := by
  by_cases need : ∃ j, r=.ordinary j ∧ j.late=true
  · obtain ⟨j,rfl,l⟩ := need
    refine ⟨(⟨w,?_⟩,u),rfl,fun _ _ _ => rfl⟩
    have sz := ok _ rfl l
    have e : stage (.ordinary j)=late j.h := by simp [stage,l]
    rw [e,S.cert]
    omega
  · exact ⟨(⟨[],Nat.zero_le _⟩,u),rfl,fun j e h => False.elim (need ⟨j,e,h⟩)⟩

end Seed

abbrev Primary (n : Nat) (E : Type) (_ : Index n) := Fin n × E

abbrev Clock (S : Seed σ) (A E : Type) (k : Nat) (U : Demand (n+4)) (δ : Int) (f c : Nat) :=
  Dispatch (Primary n E) (S.records A k U) δ f c

theorem existsClock (S : Seed σ) (a : Listed A) (e : Listed E) (k : Nat)
    (U : Demand (n+4)) (u : ∀ i p, Listed (U i p)) (d : 0<δ) (f c : Nat) :
    Nonempty (Clock S A E k U δ f c) :=
  dispatch (fun _ => (Listed.fin _).prod e) (S.listed a U u k) d f c

namespace Clock
variable {S : Seed σ} {U : Demand (n+4)} (G : Clock S A E k U δ f c)
abbrev T := Tag G.part
abbrev X := Words G.part

def B := S.transfer G.part k
def hint (t : G.T) := (G.label t.1 t.2).1.1
def stamp (t : G.T) : Alphabet (Primary n E) f := ⟨t.1,G.label t.1 t.2⟩
def info (t : G.T) : Info n E := (role t.1 (G.hint t),(G.label t.1 t.2).1.2)
def cert (t : G.T) : Word A := (G.aux t.1 t.2).1.val
def data (t : G.T) : U t.1 (past G.part t.1) := (G.aux t.1 t.2).2

noncomputable def place (guard : G.T → Guard (S.order G.part)) :=
  G.B.place G.hint guard

end Clock
end GSH.Scaled

