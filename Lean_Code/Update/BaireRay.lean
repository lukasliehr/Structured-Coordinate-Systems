module

public import Lean_Code.Update.BaireWindow
public import Lean_Code.Update.Selection
public import Lean_Code.Update.Gap
public import Lean_Code.Update.Ordinary

@[expose] public section

/-! A single lattice branch covers every exponent, by lowering the auxiliary
cost exponent separately in each window. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {X : Type} [TopologicalSpace X] {D J : Set ℝ} {ι : X → Raw} {s : ℝ}

theorem auxiliary_exponent (hs : 1 < s) {r : ℝ} (hr : 1 < r) :
    ∃ t : ℝ, 1 < t ∧ t < s ∧ t < r ∧ r < t/(t-1) := by
  have hc : 1 < r/(r-1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨t, ht, h⟩ := exists_between (lt_min hs (lt_min hr hc))
  obtain ⟨h₁,h₂,h₃⟩ := (show t < s ∧ t < r ∧ t < r/(r-1) by simpa only [lt_min_iff] using h)
  refine ⟨t,ht,h₁,h₂,(lt_div_iff₀ (by linarith)).mpr ?_⟩
  rw [lt_div_iff₀ (by linarith)] at h₃
  linarith

theorem window_exists (L : LatticeDensity) (hs : 1 < s) (hD : D ⊆ Ioi 1) (hi : OrdConnected D)
    (htop : IsOpen D ∨ IsClosed D) (p : ℝ) (hp : p ∈ D) :
    ∃ (J U : Set ℝ), GoodWindow s D J ∧ IsOpen U ∧ p ∈ U ∧ D ∩ U ⊆ J := by
  obtain ⟨t,ht,hts,htp,hpt⟩ := auxiliary_exponent hs (hD hp)
  obtain ⟨d,hd,dens⟩ := L t p ht htp hpt
  let V := Ioo t (t/(t-1)) ∩ Ioo (p-d) (p+d)
  have hv : V ∈ 𝓝 p := inter_mem (Ioo_mem_nhds htp hpt)
    (Ioo_mem_nhds (by linarith) (by linarith))
  have sub (J : Set ℝ) (hpJ : p ∈ J) (hc : IsCompact J) (hint : OrdConnected J)
      (hdj : J ⊆ D) (hj : J ⊆ V) : GoodWindow s D J := by
    exact ⟨⟨p,hpJ⟩,hc,hint,hdj,t,ht,hts,dens J ⟨p,hpJ⟩ hc hint
      (fun _ hx => (hj hx).1) (fun _ hx => (hj hx).2)⟩
  rcases htop with ho | hcl
  · obtain ⟨a,b,hp',hn,h⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem (ho.mem_nhds hp) hv)
    exact ⟨Icc a b, interior (Icc a b), sub _ hp' isCompact_Icc ordConnected_Icc
      (fun _ hx => (h hx).1) (fun _ hx => (h hx).2), isOpen_interior,
      mem_interior_iff_mem_nhds.mpr hn, fun _ hx => interior_subset hx.2⟩
  · obtain ⟨a,b,hp',hn,h⟩ := exists_Icc_mem_subset_of_mem_nhds hv
    exact ⟨D ∩ Icc a b, interior (Icc a b), sub _ ⟨hp,hp'⟩
      (isCompact_Icc.inter_left hcl) (hi.inter ordConnected_Icc) inter_subset_left
      (inter_subset_right.trans h), isOpen_interior, mem_interior_iff_mem_nhds.mpr hn,
      fun _ hx => ⟨hx.1, interior_subset hx.2⟩⟩

theorem residual_ready (L : LatticeDensity) (H : Realizes D ι) (G : Editable s D ι)
    (hs : 1 < s) (hD : D ⊆ Ioi 1) (hi : OrdConnected D)
    (htop : IsOpen D ∨ IsClosed D) :
    ∀ᶠ x in residual X, ¬ ι x =ᵐ[volume] 0 → ∀ r ∈ D, Ready r (ι x) := by
  classical
  have h (p : D) := window_exists L hs hD hi htop p.val p.property
  choose J U hj ho hu hsub using h
  obtain ⟨c, hc, hcov⟩ := (show IsLindelof D from IsLindelof.of_coe).elim_countable_subcover U ho
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hu _⟩)
  have hall := (eventually_countable_ball hc).mpr (fun p _ => residual_ready_on H G hD (hj p))
  filter_upwards [hall] with x hx h0 r hr
  obtain ⟨p, hp, hp'⟩ := mem_iUnion₂.mp (hcov hr)
  exact hx p hp h0 r (hsub p ⟨hr,hp'⟩)

theorem eligible_nonzero {even : Bool} {v : Raw} (h : Eligible v D even) : ¬ v =ᵐ[volume] 0 := by
  obtain ⟨⟨F, hF, -⟩, -⟩ := h
  intro h0
  obtain ⟨x,hx⟩ := h0.exists
  exact (hF.2 x).2.ne' hx

theorem selected (L : LatticeDensity) (hs : 1 < s) (hD : D ⊆ Ioi 1) (hi : OrdConnected D)
    (htop : IsOpen D ∨ IsClosed D) (T : HasTemplates s D false) : SelectedRay D := by
  obtain ⟨X,top,baire,ne,ι,A⟩ := T
  have G : Editable s D ι := by
    intro U ho hn
    obtain ⟨x,hx,hc,hy,-,ha,-⟩ := A.dense U ho hn
    exact ⟨x,hx,hc,hy,ha rfl⟩
  have H := residual_ready L ⟨A.mem,A.uniform⟩ G hs hD hi htop
  obtain ⟨x,hx,h⟩ := (dense_of_mem_residual
    (inter_mem A.residual_good (show {x | ¬ ι x =ᵐ[volume] 0 → ∀ r ∈ D, Ready r (ι x)}
      ∈ residual X from H))).nonempty
  have hp := h (eligible_nonzero hx)
  obtain ⟨⟨F,hF,-⟩,hd,hI⟩ := hx
  exact ⟨F, ι x, hF, hd, hI rfl, fun r hr => ⟨hD hr, hp r hr⟩⟩

theorem rays (L : LatticeDensity) (T : EntireSpaces) : RaySelection := by
  intro s hs
  obtain ⟨closed,opened⟩ := T.1 s hs
  exact ⟨selected L hs (fun _ hr => hs.trans_le hr) ordConnected_Ici (.inr isClosed_Ici) closed,
    selected L hs (fun _ hr => hs.trans hr) ordConnected_Ioi (.inl isOpen_Ioi) opened⟩

theorem translates (L : LatticeDensity) (T : EntireSpaces) : Goal.translate_basis :=
  translate_basis_of ordinaryAssembly (rays L T)

theorem common (L : LatticeDensity) (T : EntireSpaces) : Goal.common_generator :=
  common_generator_of ordinaryAssembly (rays L T) exponentGap

end SCSUpdate.Density
