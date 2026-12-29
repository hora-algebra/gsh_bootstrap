module

public import GSH.Pinning.Config

@[expose] public section

/-!
Choose a guard on each concrete tag. The first module carries
all required fields for its native test but leaves its foreign
components variable. In every subsequent module the lower
digits can be pinned in their entirety.
-/
set_option autoImplicit false
namespace GSH.Pinning
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}

structure Assembly (P : Config E n τ) (A : Type) (k : Nat) where
  G : P.Book A k

theorem assemble (P : Config E n τ) (a : Listed A) (k : Nat) : Nonempty (Assembly P A k) := by
  obtain ⟨G⟩ := P.openBook a k
  exact ⟨⟨G⟩⟩

namespace Assembly
variable (B : Assembly P A k)

abbrev T := B.G.T
abbrev first := B.G.part (inner n)
noncomputable abbrev typeOf (t : B.T) := role t.1 (B.G.hint t)
abbrev recd (t : B.T) : P.Form := (B.G.label t.1 t.2).1.2
abbrev proj (t : B.T) := P.before (B.recd t).payload
noncomputable abbrev pre (t : B.T) : Int := (B.recd t).phase.val
noncomputable abbrev fixed (t : B.T) : Int := (B.G.data t).1.val
noncomputable abbrev stored (t : B.T) : Int := (B.G.data t).2.val
noncomputable def width (t : B.T) := P.modulus k t.1 (past B.G.part t.1)
def sent (t : B.T) (z : Int) := B.stored t=z%B.width t
abbrev pos := P.policy.positive B.first
noncomputable abbrev Q := P.seed.order B.G.part

def front (t : B.T) (e : t.1=inner n) : B.first.T :=
  cast (congrArg (fun i => (B.G.part i).T) e) t.2

noncomputable def protection (t : B.T) : Guard (P.policy.order B.first) :=
  if e : t.1=inner n then
    P.policy.inner B.first (B.front t e) (B.proj t) (B.recd t).parameter (B.recd t).summary
  else P.policy.ordinary B.first (B.typeOf t) (B.proj t) (B.recd t).parameter

noncomputable def below (t : B.T) : Guard B.Q :=
  guarded (B.protection t) P.fp B.pos (B.pre t)

noncomputable def guard (t : B.T) : Guard B.Q :=
  if t.1=inner n then B.below t else pin (B.below t) (B.fixed t)

noncomputable def offset (t : B.T) : Int :=
  match B.typeOf t, (B.recd t).plan with
  | .ordinary i,.inr (a,_) => if i.late then (a.val:Int)+P.D*B.fixed t else 0
  | _,_ => 0

noncomputable def W : Wiring B.G P.Y E P.d τ where
  guard := B.guard
  mode := fun t => (B.recd t).tail
  plan := fun a => a.2.1.2.plan
  project := fun a => a.payload
  fine := fun l => (.ordinary ⟨l.1.1,false⟩,l.1.2)
  offset := B.offset
  tp := P.tp
  exponent := P.exp
  mult := rfl
  dp := P.dp
  tol := by decide
  room := P.wide

noncomputable def F := B.W.frame
noncomputable def N := B.W.P.N
theorem total : B.F.N=B.N := B.W.C.total
theorem fineOrder : B.F.D=P.D := rfl
theorem info (t : B.F.Tag) : B.F.info t=(B.typeOf t.1,(B.recd t.1).payload) := rfl

theorem lowL {t : B.T} {g : Int} (h : (B.guard t).L g) :
    (B.below t).L g := by
  unfold guard at h
  split at h
  · exact h
  · exact h.1

theorem lowR {t : B.T} {g : Int} (h : (B.guard t).R g) :
    (B.below t).R g := by
  unfold guard at h
  split at h <;> exact h

theorem locked {t : B.T} {g : Int} (h : (B.guard t).L g) (e : t.1≠inner n) :
    g=B.fixed t := by
  rw [guard,ite_eq_right e] at h
  exact h.2

end Assembly
end GSH.Pinning

