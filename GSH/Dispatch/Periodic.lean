module

public import GSH.Dispatch.Calibrated

@[expose] public section

/-!
Rich periodic intervals supply a past marker with all of its
forward reading visible. On an interval without such markers
the center used by all trials is common. This covers the
vacuous coarse requirement in §20.5.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
namespace Clock
variable (C : Clock D a) {v : Fin n → D.Request} {x : Fin n → Int}
  {h : Int} {marker : Int → Prop}

def visible (L : Lamp A) (f : High.Line A) (δ c : Int) :=
  ∃ t, L.right f t ∧ 3*(c-t)≤δ ∧ t≤c-L.k

def range (v : Fin n → D.Request) (f : High.Line A) (δ : Int) (x : Fin n → Int) :=
  (∃ t, ∀ s, C.fixed (v s) (x s) t) ∨ ∀ s, visible L f δ (x s)

theorem clears (ok : C.range v f δ x) (e : ∀ s, (v s).future.2=s) (h : Int) :
    D.E.Clears (L.right f) C.coarse δ h x := by
  rcases ok with ⟨t,hit⟩|past
  · exact D.E.calibrated (b:=t) (fun s => ⟨_,hit s,e s⟩)
  refine ⟨0,?_⟩
  intro s gap no
  obtain ⟨t,marked,near,left⟩ := past s
  obtain ⟨w,a⟩ := Channel.next_exists (h:=h) marked (by omega)
  exact False.elim (no ⟨w,a,Int.le_trans (a.2.2 t marked (by omega)) left⟩)

theorem full (S : Stretch L f g q d l r) (has : L.B≤q)
    (space : 3*(L.k+q)≤δ) (left : l+L.k+q≤c) (right : c≤r) :
    visible L f δ c := by
  obtain ⟨t,w,b⟩ := L.triggered S.least has (c-L.k-q)
  have h := w.2.1
  exact ⟨t,L.future f g _ (fun x lo hi => S.pure x (by omega) (by omega)) w.1,
    by omega,by omega⟩

def limit (L : Lamp A) (q δ : Int) :=
  if q<L.B then 0 else trigger δ

theorem periodic (S : Stretch L f g q d l r) (space : 3*(L.k+q)≤δ)
    (left : ∀ s, l+L.k+q≤x s) (right : ∀ s, x s+L.k≤r)
    (hit : ∀ s, (C.demand (v s) (limit L q δ)).Passes d j f (x s)) :
    C.range v f δ x := by
  by_cases has : L.B≤q
  · exact Or.inr (fun s => full S has space (left s) (by have := right s;have := L.kp;omega))
  have h := Int.lt_of_not_ge has
  obtain ⟨w,u,b,z,t,read⟩ := S.seen h
  refine Or.inl ⟨t,fun s => ?_⟩
  have ok := hit s
  rw [limit,ite_eq_left h] at ok
  apply C.interior _ ok
  exact (blank S.least h S.pure).same read u b (by have := left s;have := S.least.1;omega)
    (by have := right s;omega)

theorem thin (S : Stretch L f g q d l r) (wide : d≤trigger δ) (w : D.Request) (τ : Int) :
    ∃ i k, Slot (C.demand w (limit L q δ)) f g q d l r τ i k := by
  by_cases h : q<L.B
  · exact S.unmarked h _ _
  apply S.marked (by omega)
  change d≤limit L q δ
  rwa [limit,ite_eq_right h]

end Clock
end
end GSH.Dispatch
