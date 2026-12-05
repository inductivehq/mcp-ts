<!-- specgen:start -->

# specgen

For feature changes, intent cards, Lean specs, or guarantee reports,
load the specgen skill before drafting cards, changing implementation or specs, or
running the workflow. Use native skill activation when available; otherwise read
[the full procedure](.agents/skills/specgen/SKILL.md) directly. Resolve this path
relative to the directory containing this AGENTS.md. If the skill cannot be loaded,
report the missing instructions and pause dependent work.

## Essential rules

- Carry one behavior proposal through propose, review, implementation, and report;
  intent and design questions belong to the same conversation. Specgen report --status
  and lower support these stages.
- Resolve material product choices before dependent work. Explicit human decisions authorize
  behavior; silence, defaults, dismissal, code behavior, and passing checks do not.
- Review the current claims, scenarios, and assumptions with the human. Record intent
  decisions through review; do not hand edit acceptance.
- Implement accepted claims using the current design, keeping domain logic in a verifiable
  functional core with narrow I/O, storage, and styling boundaries.
  Keep unresolved questions and dependent work visible; reuse unchanged accepted decisions.
- Preserve the full claim and expose expressibility blockers. Never weaken intent for a proof.
- Claim verification only from a freshly verifying guarantee report. Distinguish executable
  scenarios and code proof.

<!-- specgen:end -->
