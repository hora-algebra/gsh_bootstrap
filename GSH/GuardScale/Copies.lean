module

public import GSH.GuardScale.Reserve

@[expose] public section

/-!
Each forbidden inner address costs a single actual copy number.
The reserve thus pays for both tests even under the universal
quantification over all offerings at a prescribed request.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)
    {x y z α β a b : Int} {t : B.T}
variable {u v : B.W.P.Arm} {l r l' r' : Field B A P R}
variable {q q' : B.F.Tag}
variable {A₀ : A} {p : P} {Δ : Int → Prop}
    {role : Physical.Role n} {param : G.B} {j : G.J} {o : Int}
    {D : B.Draft z role j param o} {req : Assembly.Request D}
    {i : Fin G.copies}


abbrev nth (k : B.first.T) := B.G.copy (Scaled.inner n) k

theorem flown {t : B.T} (e : t.1=Scaled.inner n) :
    nth B (B.front t e)=B.G.copy t.1 t.2 := by
  obtain ⟨j,k⟩ := t
  change j=Scaled.inner n at e
  subst j
  rfl

theorem state (e : unshifted B q) :
    (H.key B q.1).lamp=(H.cmd B q.1).lamp ∧
    (H.key B q.1).knob=some (H.cmd B q.1).knob := by
  rcases e with v|v
  · rw [key,dite_eq_left ((B.is_inner _).mpr v)]
    exact ⟨rfl,rfl⟩
  · have i : B.typeOf q.1=.outer := v
    have no : q.1.1≠Scaled.inner n := fun h => by cases i.symm.trans ((B.is_inner _).mp h)
    rw [key,dite_eq_right no,i]
    exact ⟨rfl,rfl⟩

theorem issued (d : req.Issued i q x y) :
    H.cmd B q.1=H.params param ∧ H.out B q.1=H.right j ∧
    B.typeOf q.1=role := by
  refine ⟨congrArg H.params d.2.2.1,?_,congrArg Prod.fst d.1.1⟩
  exact congrArg H.right ((congrArg G.before (congrArg Prod.snd d.1.1)).trans req.early)

def survives (Δ : Int → Prop) (A₀ : A) (p : P) (q : B.F.Tag) (x : Int) :=
  unshifted B q ∧ (H.key B q.1).atPhase A₀ p ∧
    ∀ r, H.East B q (z-x) r →
      ∀ d, Δ d → H.foreignOK B q A₀ r d ∧ H.phaseOK B A₀ p r d

namespace Reserve
variable {H B} (s : H.Reserve B z Δ A₀ p)

def inputs (plain : Bool) : Params A P := ⟨some (A₀,p),plain,s.knob,s.index⟩

def lost (_s : H.Reserve B z Δ A₀ p) (i : Fin G.copies) :=
  ∃ j, H.badName B z Δ A₀ (.inl j) ∧ nth B j=i

theorem few : Mix.Small s.lost 82 := s.inner.image (nth B)

theorem holds (kind : role=.inner ∨ role=.outer) (d : req.Issued i q x y)
    {plain : Bool} (memo : H.params param=s.inputs plain)
    (keep : ¬s.lost i) :
    H.survives B (z:=z) Δ A₀ p q x := by
  have e := (H.issued B d).1.trans memo
  have k := (H.issued B d).2.2
  have m : unshifted B q := kind.imp (k.trans ·) (k.trans ·)
  obtain ⟨u,v⟩ := H.state B m
  rw [e] at u v
  have actual : (H.key B q.1).atPhase A₀ p := u
  obtain ⟨l,w⟩ := H.west_exists B d.1.2.2.1
  have sum : x+y=z := d.1.2.2.2.2
  refine ⟨m,actual,?_⟩
  intro r E a b
  rw [show z-x=y by omega] at E
  refine ⟨?_,allows_phase w E sum actual v s.phase b⟩
  rcases kind with j'|j'
  · have hit := k.trans j'
    have rank := flown B ((B.is_inner _).mpr hit)
    exact allows_name w E sum ⟨_,actual⟩ (H.address B hit)
      (fun bad => keep ⟨_,bad,rank.trans d.2.1⟩) b
  · have hit := H.external B (k.trans j')
    rw [e] at hit
    exact allows_name w E sum ⟨_,actual⟩ hit s.outer b

end Reserve
end Binding
end
end GSH.GuardScale

