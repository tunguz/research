"""Build results.json for the L1 source verification (verifier of track L). No computation: records what each web source says."""
import json, os
out = {
 "claim_id": "L1",
 "verifier_lens": "open each cited source (web pages only); check existence, citation details, content; flag misattributions, overstated readings, missing caveats",
 "date": "2026-12-07",
 "wall_time_minutes": "about 25 of 60",
 "cpu_processes_used": 1,
 "method": "WebFetch (model summaries of HTML) and WebSearch; no downloads; no gated material",
 "verdict": {"refuted": False, "overstated": True, "confidence": "high",
             "summary": "All load-bearing citations exist and say what L1 states. Overstatement is wording-level only: the negative statements are search results, 'at any state' read literally conflicts with state-specific no-go results (Renner et al. 2026; Scarani 2008), and Titov's 4x12 is an unreviewed GitHub submission whose 12-optimality covers only four MUBs at Phi_3."},
 "subclaims": [
  {"text": "Record is Cabello's 5x9 (arXiv:2508.07335v3, PRL 135, 190203)", "status": "confirmed",
   "evidence": "arXiv abs: v3 7 Nov 2025, journal-ref PRL 135, 190203 (2025); Crossref DOI 10.1103/fx9d-488z: PRL 135(19) 190203, online 2025-11-06, title 'Simplest Kochen-Specker Set'. HTML v3: Alice 5, Bob 9, 45 contexts, maximally entangled, W_C=44/45; minimality only within this KS set; 14-basis minimality conjectured in Conclusions; Table 1 has 8-9, 8-9, 7-9, 7-9, 5-9 only."},
  {"text": "Next best is Titov's 4x12 = 48 (OpenRSI issue #252; checker improves_record false)", "status": "confirmed, caveat",
   "evidence": "Issue #252 by DTitovAI opened 2026-12-05, accepted 2026-12-07; checker JSON (Dec 6 and Dec 7): valid true, level A, milestone L1, score 48, improves_record false. Only PC-1816 issue in repo.",
   "caveat": "Unreviewed submission (README: local-weight bound and fixed-basis optimum 'require proof review'); Bob's 12 settings are four-outcome POVMs on Hesse rays; the 12-optimality, even if correct, is only for four MUBs at Phi_3 and does not exclude 4x10 or 4x11 at Phi_3. No other construction with product 46-48 found (46 and 47 need a party with <= 2 inputs)."},
  {"text": "Smaller known games use local dimension >= 4: magic square d=4; Lalonde 2608.05378 Thm 1.1 (4x3, d=6); Chen 2609.24349 (4x3, d=5); Mancinska 2610.06512 (d=5)", "status": "confirmed",
   "evidence": "Lalonde Thm 1.1: inputs 4 and 3, outputs 6, 'entangled state of local dimension 6'. Chen: 4 and 3 questions, 5 answers, 'from six to five dimensions', state (2,2,2,2,1)/sqrt17. Mancinska: Flagged Magic Square 5x5 questions, local space C+C^2xC^2 (dim 5), Schmidt coefficients proportional to (1,sqrt2,sqrt2,sqrt2,sqrt2). Magic square: two qubit pairs, d=4 (standard)."},
  {"text": "No construction in the literature gives a two-qutrit perfect game with product below 45", "status": "consistent with all checks (negative search)",
   "evidence": "Cabello Table 1; Trandafir-Cabello Sec. IV (7x9, 8x9, 7x13); Kernaghan v9 Table 10 and the exact data file bpqs_exact_v10.jsonl (min 45, not inspected by track L); Renner et al. give no Bob count; Lalonde's m=3 enumeration failed; 8 web searches found nothing below 45. CHTW Kochen-Specker game uses two qutrits but ~527 input pairs."},
  {"text": "No paper or preprint excludes 5x8, 6x7, 7x6, 4x10 or 4x11, at any state or even at Phi_3", "status": "confirmed for exclusions valid for all states; wording caveat",
   "evidence": "Strongest general bounds: GMS 2007 (no 2-input party), Zambrini Cruzeiro-Cabello 2611.36617 Thm 1 + App. C.3 (three measurements, two with <=3 outcomes), Trandafir-Cabello Cor. 1 (|X|+|Y| >= 8), Cabello 2311.17735 Thm 2 (3x3 maximal observables). Li et al. 2604.19947 only covers KS sets containing the 25-ray SI-C set. 14-basis minimality is a conjecture. Exclusions within specific KS sets (Cabello's 14-basis set; Kernaghan's nine sets) or specific bases (Titov, four MUBs) are not general.",
   "caveat": "Renner et al. 2604.26605 (Results 3-4; abstract: some pure states are not fully nonlocal in every dimension) and Scarani 2008 exclude every perfect strategy, hence every shape, at sufficiently unbalanced Schmidt spectra. So 'at any state' must be read as 'for all states'."}
 ],
 "minor_findings": [
  "arXiv:2311.17735 Conjecture 2 is literally |X|=9, |Y|=7 (track writes 7x9); same product 63.",
  "Kernaghan: the track cites 'v1 Sec. 7.4.1 Table 11'; in v9 the bipartite table is Table 10 in Sec. 7.4.1 (numbering differs by version). v9 has no product below 45; the v10 exact data file has none either.",
  "Kernaghan arXiv:2603.16988 abs page lists v10 (23 Nov 2026) as latest while its comments field refers to 'Version 11' (tag v11.1).",
  "Pavicic arXiv:2512.10483 is not only a priority/definition dispute: it asserts 'many 3D contextual sets with a smaller number of complete bases' and calls a partially extended Yu-Oh set 'a KS set (in Cabello's notation, non-KS in our) with 13 complete bases'. That set is a subset of the KS-colourable 25-ray SI-C set (Li et al. 2604.19947), so it cannot support a perfect strategy. It claims no game, so L1 stands.",
  "Renner et al. App. F five-basis construction: 'employed in Ref. [16]'; the visible text does not name Cabello, so the 'Cabello-type bases' attribution rests on the research prompt."
 ],
 "not_checked": [
  "Titov proof.md and four-bases.md contents (only README and issue read)",
  "Scarani 2008 PRA 77, 042112 text (not needed for L1)",
  "Exact v1 text of Kernaghan (checked v9 and v10 instead)",
  "Full Gisin-Methot-Scarani and Brassard-Methot-Tapp texts (abstracts only)"
 ],
 "files": ["results.json", "sources.log", "build_results.py"]
}
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "results.json"), "w") as f:
    json.dump(out, f, indent=1)
print("ok")
