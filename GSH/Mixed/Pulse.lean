module

public import GSH.Mixed.HotValid

@[expose] public section

/-!
Between two successive payments every explicit operation affects
only the product. At the last symbol a correction can also be
added. The marked answers recording this may be read on different
completions, as immediate questions are causal.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M V I D P : Type} {d : Nat}
variable (q : Inquiry (Symbol α M D d) I V) (T : Action α M V)

def Quiet (p x : Tape α M D d) :=
  ∀ l r, x=l++r → l≠[] → ∃ y, q.instant (p++l) y=some T.zero

/-- A settled accounting on x, including any stamp steps after
the last letter and the numerical operation at a hard seal. -/
def Pulse (p x : Tape α M D d) (b : V) :=
  x=[] ∧ b=T.zero ∨
  ∃ l a y, x=l++[a] ∧ Quiet q T p l ∧ q.instant (p++x) y=some b

variable {q T} {x p : Tape α M D d} {b : V}

theorem Quiet.left (h : Quiet q T p x) {a : Symbol α M D d} {w : Tape α M D d}
    (e : x=a::w) : (∃ y, q.instant (p++[a]) y=some T.zero) ∧ Quiet q T (p++[a]) w := by
  refine ⟨h [a] w e (by simp),?_⟩
  intro l r eq _
  rw [List.append_assoc]
  exact h (a::l) r (by simp [e,eq]) (by simp)

theorem Quiet.account (h : Quiet q T p x) : Pulse q T p x T.zero := by
  by_cases a : x=[]
  · exact Or.inl ⟨a,rfl⟩
  obtain ⟨y,z⟩ := h x [] (List.append_nil _).symm a
  have split : ∃ l a, x=l++[a] := by
    have e := List.reverse_reverse x
    cases f : x.reverse with
    | nil => rw [f] at e; exact False.elim (a e.symm)
    | cons b u => exact ⟨u.reverse,b,by rw [f,List.reverse_cons] at e; exact e.symm⟩

  obtain ⟨l,c,e⟩ := split
  refine Or.inr ⟨l,c,y,e,?_,z⟩
  intro t r eq ne
  exact h t (r++[c]) (by rw [e,eq,List.append_assoc]) ne

namespace Inquiry.Reader
variable (c : q.Reader) (test : q.Tests)
include test

theorem empty_span (h : Quiet q T p x) (z : V) :
    c.pass T (c.C.act p,z) x=(c.C.act (p++x),T.act z (Tape.prod T x)) := by
  induction x generalizing p z with
  | nil => simp [Tape.prod,T.id]
  | cons a x ih =>
    obtain ⟨⟨y,e⟩,rest⟩ := h.left rfl
    rw [pass_cons,c.settled T test e,T.origin,ih rest,List.append_assoc,T.action]
    rfl

theorem total (laws : Laws T) (h : Pulse q T p x b) (z : V) :
    c.pass T (c.C.act p,z) x=
      (c.C.act (p++x),T.plus (T.act z (Tape.prod T x)) b) := by
  rcases h with ⟨rfl,rfl⟩|⟨l,a,y,rfl,h,e⟩
  · simp [Tape.prod,T.id,T.origin]
  rw [←List.append_assoc] at e
  rw [pass_append,c.empty_span test h,pass_cons,c.settled T test e,
    pass_nil,List.append_assoc,Tape.prod_append laws,Tape.prod_single laws,T.action]

end Inquiry.Reader

namespace Interface
variable {c : q.Reader} (H : Interface c P)
variable {t : Wire α M D P d}

theorem early (test : q.Tests) (laws : Laws T) (h : Pulse q T p t.bare b)
    (z : V) (openEnd : Tape.seals t=0) :
    H.walk T (c.C.act p,z) t=
      (c.C.act (p++t.bare),T.plus (T.act z (Tape.prod T t)) b) := by
  rw [H.plain T _ openEnd,c.total test laws h,Wire.bare_prod]

theorem closing (test : q.Tests) (laws : Laws T) (h : Pulse q T p t.bare b)
    (z : V) (finish : Tape.Through t) :
    (H.walk T (c.C.act p,z) t).2=T.plus (T.act z (Tape.prod T t)) b := by
  rw [(H.through T _ finish).1,c.total test laws h,Wire.bare_prod]

end Interface
end
end GSH.Mixed.Cold
