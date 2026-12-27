"""Export six reading copies from the typeset manuscript. Requires pypdf 6.7.5."""
from pathlib import Path
import argparse
import re
from pypdf import PdfReader, PdfWriter
from pypdf.generic import ArrayObject, Fit, NameObject, TextStringObject

root = Path(__file__).resolve().parent.parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("output", type=Path, help="new folder for the reading copies")
args = cli.parse_args()
reader = PdfReader(root / "Submission/choptuik-spherical-threshold.pdf")
dests = reader.named_destinations
entries = re.findall(r"\\guideentry\{(\w+)\}\{([^}]+)\}", (root / "LaTeX/paper.tex").read_text())
starts = [reader.get_destination_page_number(dests[f"supp.{i}"]) for i in range(1, 7)]
starts.append(len(reader.pages))
locations = {name: reader.get_destination_page_number(d) for name, d in dests.items()}


def outlines(writer, items, first, last, parent=None):
    last_item = parent
    for item in items:
        if isinstance(item, list):
            outlines(writer, item, first, last, last_item)
            continue
        number = reader.get_destination_page_number(item)
        last_item = parent
        if first <= number < last:
            last_item = writer.add_outline_item(item.title, number-first, parent=parent,
                                                fit=Fit.xyz(item.left, item.top, None))



if starts != [92, 119, 144, 153, 187, 207, 236] or len(entries) != 6:
    raise ValueError("Review the supplement boundaries for this edition.")
args.output.mkdir(parents=True)
for i, (key, heading) in enumerate(entries, 1):
    first, last = starts[i-1:i+1]
    w = PdfWriter()
    for n in range(first, last):
        page = w.add_page(reader.pages[n])
        # Preserve web links and links within this supplement. A reference to
        # another part of the volume remains visible as ordinary printed text.
        if "/Annots" in page:
            kept = ArrayObject()
            for ref in page["/Annots"]:
                action = ref.get_object()["/A"]
                if action["/S"] == "/URI" or first <= locations[action["/D"]] < last:
                    kept.append(ref)
            page[NameObject("/Annots")] = kept
    for name, number in locations.items():
        if first <= number < last:
            array = ArrayObject([w.pages[number-first].indirect_reference, *dests[name].dest_array[1:]])
            w.add_named_destination_array(TextStringObject(name), array)
    outlines(w, reader.outline, first, last)
    w.set_page_label(0, last-first-1, style="/D", start=first+1)
    meta = {field: reader.metadata[field] for field in
            ["/Author", "/Affiliation", "/Email", "/Keywords", "/CreationDate"]}
    meta["/Title"] = f"Supplement S{i}. {heading}"
    meta["/Subject"] = reader.metadata.title
    w.add_metadata(meta)
    target = args.output / f"S{i}-{key}.pdf"
    with target.open("xb") as stream:
        w.write(stream)
    print(target.name, f"pages {first+1}–{last}", flush=True)
