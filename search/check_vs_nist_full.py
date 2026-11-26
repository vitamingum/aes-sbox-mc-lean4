#!/usr/bin/env python3
"""Programmatically compare local circuits against EVERY circuit in NIST's
usnistgov/Circuits `aes-sbox/` (111 files) and `aes-invsbox/` (103 files)
at pinned commit `12030e3` (2026-11-26). Never relies on README summary tables!"""
import json, os, re, urllib.request

NIST_SHA = "12030e3"
CACHE_JSON = "search/nist_cache/nist_12030e3_index.json"

def load_nist_index():
    os.makedirs("search/nist_cache", exist_ok=True)
    if os.path.exists(CACHE_JSON):
        return json.load(open(CACHE_JSON, encoding="utf-8"))
    idx = {"sha": NIST_SHA, "aes-sbox": [], "aes-invsbox": []}
    for sub in ("aes-sbox", "aes-invsbox"):
        url = f"https://api.github.com/repos/usnistgov/Circuits/contents/data/slp/aes/{sub}?ref={NIST_SHA}"
        items = json.loads(urllib.request.urlopen(url).read())
        for it in items:
            nm = it["name"]
            m = re.search(r"-a(\d+)-ad(\d+)-g(\d+)-gd(\d+)-", nm)
            if m:
                idx[sub].append({
                    "name": nm,
                    "A": int(m.group(1)),
                    "AD": int(m.group(2)),
                    "G": int(m.group(3)),
                    "GD": int(m.group(4)),
                })
    json.dump(idx, open(CACHE_JSON, "w", encoding="utf-8"), indent=2)
    return idx

def classify_point(sub, A, AD, G, GD, idx=None):
    if idx is None:
        idx = load_nist_index()
    pts = idx[sub]
    # Exact tie?
    ties = [p["name"] for p in pts if (p["A"], p["AD"], p["G"], p["GD"]) == (A, AD, G, GD)]
    if ties:
        return "TIE", ties
    # Dominated by any NIST circuit (A'<=A, AD'<=AD, G'<=G, GD'<=GD)?
    dom_by = [p["name"] for p in pts if p["A"] <= A and p["AD"] <= AD and p["G"] <= G and p["GD"] <= GD]
    if dom_by:
        return "DOMINATED", dom_by
    # Strictly dominates any NIST circuits?
    strictly_doms = [p["name"] for p in pts if A <= p["A"] and AD <= p["AD"] and G <= p["G"] and GD <= p["GD"]
                     and (A, AD, G, GD) != (p["A"], p["AD"], p["G"], p["GD"])]
    # Check extreme milestones within (<=A, <=AD)
    same_cat = [p for p in pts if p["A"] <= A and p["AD"] <= AD]
    min_G = min((p["G"] for p in same_cat), default=9999)
    min_GD = min((p["GD"] for p in same_cat), default=9999)
    tags = []
    if G < min_G:
        tags.append(f"NEW_MIN_G(<{min_G})")
    if GD < min_GD:
        tags.append(f"NEW_MIN_GD(<{min_GD})")
    if strictly_doms:
        tags.append(f"STRICTLY_DOMINATES({len(strictly_doms)})")
    if not tags:
        tags.append("NEW_PARETO_TRADEOFF")
    return "+".join(tags), strictly_doms

def download_true_best(idx):
    want = {
        "aes-sbox": [
            "aes-sbox-a28-ad5-g124-gd27-xx96-26.circ.txt",
            "aes-sbox-a28-ad4-g131-gd31-xx103-43.circ.txt",
            "aes-sbox-a35-ad3-g172-gd14-xx137-30.circ.txt",
            "aes-sbox-a35-ad3-g183-gd13-xx148-29.circ.txt",
        ],
        "aes-invsbox": [
            "aes-invsbox-a28-ad5-g126-gd27-xx98-26.circ.txt",
            "aes-invsbox-a28-ad5-g129-gd22-xx101-30.circ.txt",
            "aes-invsbox-a35-ad3-g149-gd26-xx114-32.circ.txt",
            "aes-invsbox-a35-ad3-g190-gd14-xx155-27.circ.txt",
        ],
    }
    for sub, fns in want.items():
        for fn in fns:
            out = os.path.join("search/nist_cache", fn)
            if not os.path.exists(out):
                url = f"https://raw.githubusercontent.com/usnistgov/Circuits/{NIST_SHA}/data/slp/aes/{sub}/{fn}"
                open(out, "wb").write(urllib.request.urlopen(url).read())
                print(f"[DL] {fn}")

if __name__ == "__main__":
    idx = load_nist_index()
    print(f"Loaded NIST index @ {idx['sha']}: {len(idx['aes-sbox'])} forward, {len(idx['aes-invsbox'])} inverse")
    download_true_best(idx)
    print("\n=== Checking current circuits/ against FULL NIST 12030e3 ===")
    for fn in sorted(os.listdir("circuits")):
        if not fn.endswith(".circ.txt"): continue
        sub = "aes-invsbox" if "invsbox" in fn else "aes-sbox"
        m = re.search(r"-a(\d+)-ad(\d+)-g(\d+)-gd(\d+)-", fn)
        if m:
            A, AD, G, GD = map(int, m.groups())
            status, detail = classify_point(sub, A, AD, G, GD, idx)
            print(f"  {fn:48s} -> {status} {detail[:2]}")
