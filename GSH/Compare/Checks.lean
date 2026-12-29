module

public import GSH.Compare.Split

@[expose] public section

/-! On reserved names the unilateral tests can always be passed. -/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

namespace Book
variable {a : Book D E G T} {x y z : Word D E G T} {r : Report D E G}

open Pack
variable {c : Card D E G}

theorem fixedL {y' : Word D E G T} (w : a.Q i y) (w' : a.Q i y') :
    a.watchL i r (valSum x y') c ↔ a.watchL i r (valSum x y) c := by
  unfold watchL
  cases h : a.tag i with
  | inl b =>
    obtain ⟨d,e⟩ := b
    obtain ⟨j,q⟩ := w.low h
    obtain ⟨k,p⟩ := w'.low h
    simp only [flag,roofL,ful,valSum,k,p,j,q]
  | inr g =>
    simp only [flag,valSum,(w.high h).2.2,(w'.high h).2.2]

theorem fixedR {x' : Word D E G T} (l : a.L i x) (l' : a.L i x')
    (e : reserved (a.tag i) r) :
    a.watchR i r (valSum x' y) c ↔ a.watchR i r (valSum x y) c := by
  unfold watchR
  cases h : a.tag i with
  | inl b =>
    obtain ⟨d,f⟩ := b
    obtain ⟨j,q,w⟩ := l.low h
    obtain ⟨k,p,v⟩ := l'.low h
    simp only [flag,roofR,ful,valSum,k,p,j,q,w,v]
  | inr g =>
    obtain ⟨j,q,w,_⟩ := l.high h
    obtain ⟨k,p,v,_⟩ := l'.high h
    simp only [flag,valSum,p,q,w,v]
    have m (t : T) (h : a.ask r t) : i≠t := by
      rintro rfl
      obtain ⟨g,u,f⟩ := h
      exact e g u f
    have e₁ :
        (∀ t, a.ask r t → ∃ v, I v ∧ Close B 110 (one+v) (x' (.west t)+y (.west t))) =
        (∀ t, a.ask r t → ∃ v, I v ∧ Close B 110 (one+v) (x (.west t)+y (.west t))) := by
      apply propext
      apply forall_congr'
      intro t
      apply forall_congr'
      intro act
      rw [(k t (m t act)).1,(j t (m t act)).1]
    have e₂ :
        (∀ t, a.ask r t → Close B 3 far (x' (.east t)+y (.east t))) =
        (∀ t, a.ask r t → Close B 3 far (x (.east t)+y (.east t))) := by
      apply propext
      apply forall_congr'
      intro t
      apply forall_congr'
      intro act
      rw [(k t (m t act)).2,(j t (m t act)).2]
    rw [e₁,e₂]

theorem Realized.accept (u : a.Realized i z c x y)
    (p : a.Selected (a.tag i) r z c) (e : reserved (a.tag i) r) :
    a.acceptsL i c r x ∧ a.acceptsR i c r y := by
  obtain ⟨l,w,rfl,u,v⟩ := u
  refine ⟨⟨u,fun y' w' => (fixedL w w').mpr ?_⟩,⟨v,fun x' l' => (fixedR l l' e).mpr ?_⟩⟩
  · unfold watchL
    rw [p.truth,p.topL]
    split <;> simp
  · unfold watchR
    rw [p.truth,p.topR]
    split <;> simp

theorem Selected.offer (p : a.Selected (a.tag i) r z c) (good : a.ok z)
    (e : reserved (a.tag i) r) :
    ∃ x y, a.L i x ∧ a.Q i y ∧ valSum x y=z ∧
      a.acceptsL i c r x ∧ a.acceptsR i c r y := by
  obtain ⟨x,y,s⟩ := p.supply good
  exact ⟨x,y,s.1,s.2.1,s.2.2.1,s.accept p e⟩
end Book
end
end GSH.Compare

