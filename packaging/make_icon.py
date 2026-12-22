"""Draw the app's icon (packaging/ProofLens.ico): a lens over a turnstile, the sign for "proves".
Run once with a Python that has Pillow; the .ico is kept in the repository."""
from pathlib import Path

from PIL import Image, ImageDraw

SIZE = 512


def draw() -> Image.Image:
    image = Image.new("RGBA", (SIZE, SIZE), (0, 0, 0, 0))
    pen = ImageDraw.Draw(image)
    pen.rounded_rectangle((16, 16, SIZE - 16, SIZE - 16), radius=104, fill=(47, 95, 208, 255))
    white = (255, 255, 255, 255)
    # The turnstile ⊢
    pen.rounded_rectangle((150, 150, 186, 322), radius=14, fill=white)
    pen.rounded_rectangle((150, 218, 300, 254), radius=14, fill=white)
    # The lens around it, with its handle
    pen.ellipse((84, 84, 372, 372), outline=white, width=34)
    pen.line((336, 336, 424, 424), fill=white, width=44)
    pen.ellipse((402, 402, 446, 446), fill=white)
    return image


if __name__ == "__main__":
    target = Path(__file__).with_name("ProofLens.ico")
    draw().save(target, sizes=[(s, s) for s in (16, 24, 32, 48, 64, 128, 256)])
    print(target)
