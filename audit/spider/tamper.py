"""Negative tests directly against the algebraic verifier, bypassing SHA checks."""
from pathlib import Path
from copy import deepcopy
import json, runpy
here=Path(__file__).resolve().parent
verify=runpy.run_path(str(here/"verify.py"))["verify"]
cert=json.loads((here/"certificate.json").read_text(encoding="utf-8"))
verify(cert)
changes={"condition_multiplier":"5", "variance_factor":"2",
         "block_bound_squared":"1", "block_norm_ratio":"1/5", "block_size":3,
         "skew_norm_squared_cap":"1/3", "degree_second_moment_cap":"1/4",
         "potential_mixed_coefficient":"-1", "slack_weights":["1","1/2","0","1","1/2"],
         "square_b_coefficient":"2", "thresholds":[[4,66],[5,149],[6,316]],
         "distinct_leg_example":[2,2,5,58], "orientation":"mixed", "bound":"2^(-L-1)"}
for key,bad in changes.items():
    altered=deepcopy(cert)
    altered[key]=bad
    try:
        verify(altered)
    except ValueError:
        continue
    raise RuntimeError("tampering was accepted: "+key)
print("PASS spider negative tests", len(changes))
